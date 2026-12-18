"""Untrusted separator and field generator for the M1 projected domain."""
from generate import *
import central as c
from math import gcd,lcm
from itertools import combinations
V={k:(c.a-(a+d)/2,b-c.a,(a-d)/2) for k,(_,a,b,d) in c.tiling().items()}
def prim(v):
    n=lcm(*(int(x.q) for x in v))
    a=[int(x*n) for x in v]
    return [x//gcd(*a) for x in a]
def tup(v):return '⟨'+','.join(map(str,v))+'⟩'
def pt(k):return tup(prim((*V[k],Q(1))))
def vec(s):return '['+','.join(map(pt,s))+']'
def sub(a,b):return [x-y for x,y in zip(a,b)]
def cross(x,y):return [x[(i+1)%3]*y[(i+2)%3]-y[(i+1)%3]*x[(i+2)%3] for i in range(3)]
visited=[]
def tree(ts):
    if len(ts)==1:visited.append(ts[0]);return '(.leaf '+vec(ts[0])+')'
    for a,b,d in combinations(sorted(set(''.join(ts))),3):
        m=cross(sub(V[b],V[a]),sub(V[d],V[a]))
        if not any(m):continue
        p=prim((*m,-dot(m,V[a])))
        h=lambda k:dot(p[:3],V[k])+p[3]
        l=[s for s in ts if max(map(h,s))<=0]
        r=[s for s in ts if min(map(h,s))>=0]
        if l and r and len(l)+len(r)==len(ts):
            return '(.fork '+tup(p)+'\n  '+tree(l)+'\n  '+tree(r)+')'
    raise ValueError(ts)
s='''import Kuramoto.Near.Costs
import Kuramoto.Near.Transfer
namespace Kuramoto.Near.Central
open Kuramoto.Near.Poly Mu0 Finset
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def walls : List Plane :=
  [⟨10000,0,10000,-65⟩,⟨-10000,0,10000,-65⟩,⟨0,-10000,0,-65⟩,
   ⟨0,0,-1,0⟩,⟨-89,100,60,0⟩,⟨-60,40,43,0⟩]
lemma bounded : Bounded walls := by
  intro x hx
  by_contra! hh
  norm_num [walls,Plane.dir] at hh
  apply hx; ext <;> simp <;> linarith

lemma feasible {r v e : ℝ} (h : K r v e) : Feasible walls (r,v,e) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  norm_num [Feasible,walls,Plane.val,Plane.dir]
  (repeat' apply And.intro) <;> linarith [le_abs_self r,neg_le_abs r]
def tiles : Cell :=
  '''+tree(c.tiles)+'''
lemma checked : tiles.verify walls = true := by decide +kernel

structure Card where
  vs : List Point
  lo : ℕ
  hi : ℕ
  w : List (List ℕ)
  k : List ℕ
def Card.weight (c : Card) (i : Fin c.vs.length) (d : Fin 15) := ((c.w.getD i.val []).getD d.val 0)
def Card.ok (c : Card) := c.vs.length == 4 && c.w.length == 4 &&
  c.w.all (fun w => w.length == 15 && decide (0 < w.sum))
def Card.band (c : Card) (h : ℝ) := (c.lo:ℝ)/10000 ≤ h ∧ h ≤ (c.hi:ℝ)/10000
'''
cards=c.data('M1','cover.json')['rows']
for i,t in enumerate(cards):
    s+=f"def card{i} : Card := ⟨{vec(t['tile'])},{t['lo']},{t['hi']},{t['w']},{t['k']}⟩\n"
s+='def cards := ['+','.join('card'+str(i) for i in range(len(cards)))+']\n'
s+='''lemma cards_ok : cards.all Card.ok = true := by decide +kernel

lemma positive : ∀ c ∈ cards, ∀ i : Fin c.vs.length, ∃ d, 0 < c.weight i d := by decide +kernel

theorem covered {r v e h : ℝ} (hk : K r v e) (hp : 0 < h) (hh : h ≤ 101/10000) :
    ∃ c ∈ cards, c.band h ∧ (r,v,e) ∈ hull c.vs := by
  obtain ⟨vs,hv,hx⟩ := Cell.cover bounded (feasible hk) checked
  simp only [tiles,Cell.leaves,List.mem_append,List.mem_singleton,or_assoc] at hv
  rcases hv with '''+'|'.join(['rfl']*9)+'''
'''
for k in visited:
    a=[i for i,t in enumerate(cards) if t['tile']==k]
    def proof(i):
        return f"(refine ⟨card{i},by simp only [cards,List.mem_cons,List.mem_singleton]; tauto,?_,hx⟩; norm_num [Card.band,card{i}] <;> constructor <;> linarith)"
    if len(a)==1:
        s+='  · '+proof(a[0])+'\n'
    else:
        s+='  · rcases le_total h (60/10000) with h1|h1\n    · '+proof(a[0])+'\n    rcases le_total h (90/10000) with h2|h2\n    · '+proof(a[1])+'\n    '+proof(a[2])+'\n'
s+='end Kuramoto.Near.Central\n'
(out/'Tiles.lean').write_text(s)
