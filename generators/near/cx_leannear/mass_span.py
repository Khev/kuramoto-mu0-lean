"""Generate ordinary Lean proof terms for the short-route U1 mass estimates."""
from fractions import Fraction as F
from pathlib import Path
from math import floor,ceil
import re,ast
D=10**11
def show(x):
    return str(x) if x>=0 and x.denominator==1 else f'({x})'
def rounded(x):return F(floor(x*D),D)
class N:
    def __init__(self,exp,l,u,proof,name=None):
        self.exp,self.l,self.u,self.p=exp,F(l),F(u),proof
        if name is not None:
            self.p=name
            lines.append(f'  have {name} : Span {show(self.l)} {show(self.u)} {exp} := {proof}')
    def op(self,o,y):
        global cnt
        l,u,a,b=self.l,self.u,y.l,y.u
        if o=='/':assert a>0
        r=[eval(f's{o}t') for s in (l,u) for t in (a,b)]
        ty={'+':'add','-':'sub','*':'mul','/':'div'}[o]
        cnt+=1
        return N(f'({self.exp} {o} {y.exp})',rounded(min(r)),-rounded(-max(r)),f'Span.{ty} {self.p} {y.p} (by norm_num)','s'+str(cnt))
def build(node):
    k=ast.unparse(node)
    if k in var:return var[k]
    if isinstance(node,ast.Constant) or not re.search('[A-Za-z]',k):
        z=F(str(node.value)) if isinstance(node,ast.Constant) else F(k.replace(' ',''))
        return N('('+show(z)+')',z,z,f'(Span.pure ({show(z)}))')
    if isinstance(node,ast.UnaryOp):
        return build(ast.parse('0-('+ast.unparse(node.operand)+')',mode='eval').body)
    assert isinstance(node,ast.BinOp),k
    op={ast.Mult:'*',ast.Add:'+',ast.Sub:'-',ast.Div:'/'}[type(node.op)]
    t=build(node.left).op(op,build(node.right))
    var[k]=t
    return t
def expr(k,s,kind=''):
    p=build(ast.parse(s,mode='eval').body)
    tm=k if kind=='existing' else p.exp
    if kind=='new':
        tm=f'({k} A B C σ)'
        defs.append(f'def {k} (A B C σ : ℝ) := {p.exp}')
    var[k]=N(tm,p.l,p.u,p.p)
    if kind=='new':print(k,float(p.l),float(p.u))
var={}
lines=[]
defs=[]
cnt=0
for k in 'ABC':
    var[k]=N(k,-1,1,'(abs_le.mp h'+k+')','d'+k)
var['σ']=N('σ',0,F(1,10**5),'⟨hl,by linarith⟩','ds')
var['qStar']=N('qStar',F(650569166944798,10**15),F(650569166944800,10**15),'by constructor <;> linarith [q_bounds.1,q_bounds.2]','dq')
var['w']=N('w',F(139827813402044,10**14),F(139827813402048,10**14),'by constructor <;> linarith [w_bounds.1,w_bounds.2]','dw')
var['J']=N('J',F(7,10),F(7,10),'(Span.pure (7/10:ℝ))')
for k,s in [
 ('ell','1+qStar-(1-qStar)*w/2'),('la','(1-qStar)*w/2'),('lb','(1-qStar)/w-(1+qStar)'),
 ('b','(1+(1-qStar)*ell/w)/((1+qStar)*(1+qStar))'),('a','1-b'),('h','a*ell'),('c','b*la'),('d','b*lb'),
 ('G','h-c-d'),('x','2/(7+qStar)'),('z','1-3*x')]:
    expr(k,s,'existing')
    if k=='lb':
        lines.append(f'  have dlb : Span {show(var[k].l)} {show(var[k].u)} lb := by unfold lb; rw [← sub_eq_neg_add]; exact {var[k].p}')
        var[k].p='dlb'
    if k=='b':
        lines.append(f'  have db : Span {show(var[k].l)} {show(var[k].u)} b := by unfold b; rw [pow_two]; exact {var[k].p}')
        var[k].p='db'
for k,s in [('V','71776/100000*(A+C)-3142/1000*B'),('D','40*(A-C)'),('U','a+σ*V'),('Z','1-U'),
            ('R','w-σ*D'),('T','w+σ*D')]:
    expr('ma'+k,re.sub(r'\b([A-Z])\b',lambda t:'ma'+t[0] if t[0] in 'VUD' else t[0],s),'new')
for k,s in [('na','1+h*h/a+c*c/b'),('nb','1+d*d/b'),('ga','c*c/(maZ*b)-h*h/(maU*a)'),('gb','d*d/(maZ*b)'),('va','(x+σ*A)*ga'),
 ('vb','(x+σ*B)*gb'),('qa','(x-z+σ*(B+A/2))*G*40'),
 ('qb','G*40/w*((x-z+σ*(A+B/2))/maR-(x-z+σ*(C+B/2))/maT)'),
 ('p','775/1000')]:expr(k,s)
names=[]
for k,s in [('aa','na+2*h+J/2+G*w/2+va*(71776/100000)-qa-J'),
 ('ab','G*w-va*(3142/1000)-J'),('ac','va*(71776/100000)+qa-J'),
 ('ba','vb*(71776/100000)+G/w+qb'),('bb','nb-vb*(3142/1000)-2*d+G/w'),
 ('bc','vb*(71776/100000)+G/w-qb'),
 ('ww','(z+σ*(0-A-B-C))*(1+p*p/maZ+2*p+5)-(x+2*z)*(2*p+5)+(2*x+σ*(A+C))*5')]:
    expr(k,s,'new')
    names.append(k)
out='''import Kuramoto.Near.Range
namespace Kuramoto.Near.Ultra
open Mu0
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedVariables false
'''+ '\n'.join(defs)+'''
lemma slopes {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    '''+' ∧\n    '.join(f'Span {show(var[k].l)} {show(var[k].u)} {var[k].exp}'for k in names)+''' := by
'''+'\n'.join(lines)+'\n  exact ⟨'+','.join(var[k].p for k in names)+'⟩\nend\nend Kuramoto.Near.Ultra\n'
Path('lean/Kuramoto/Near/Slopes.lean').write_text(out)
prefix,old=out.split('lemma slopes',1)
record=old.split(' := by\n',1)[0]
pos=['a','b','maU','maZ','maR','maT']
conj=' ∧ '.join('0 < '+var[k].exp for k in pos)
full=out.replace('lemma slopes','lemma enclosed').replace(' := by\n  have dA', ' ∧\n    '+conj+' := by\n  have dA')
full=full.split('  exact ⟨'+var['aa'].p)[0]
full+='  refine ⟨'+','.join([var[k].p for k in names]+['?_']*6)+'⟩\n'
for k in pos:full+=f'  · exact lt_of_lt_of_le (by norm_num) {var[k].p}.1\n'
args=record.split(' :\n')[0]
full+='lemma slopes'+record+''' := by
  obtain ⟨l,m,n,o,p,q,r,_⟩ := enclosed hA hB hC hl hu
  exact ⟨l,m,n,o,p,q,r⟩
lemma regular'''+args+' :\n    '+conj+''' := by
  exact (enclosed hA hB hC hl hu).2.2.2.2.2.2.2
end
end Kuramoto.Near.Ultra
'''
Path('lean/Kuramoto/Near/Slopes.lean').write_text(full)
