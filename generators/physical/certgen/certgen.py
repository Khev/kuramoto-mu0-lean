#!/usr/bin/env python3
"""certgen.py NAME [fsdp options]: solve, round the dual to integers, check exactly (port of the Lean checker), write Lean."""
import sys, json, math, re, argparse, pickle, os
from fractions import Fraction as F
from collections import defaultdict
import numpy as np, fsdp
ap = argparse.ArgumentParser(); ap.add_argument('name'); ap.add_argument('--mu', default='6929/10000'); ap.add_argument('--r4', default='27/125,3/10')
for o, d in (('R', 8), ('K', 7), ('win', 8), ('A', 8), ('Amin', 0), ('pgw', 16), ('vw', 8), ('ct', 8), ('bits', 36), ('threads', 2)): ap.add_argument('--' + o, type=int, default=d)
ap.add_argument('--box', default=''); ap.add_argument('--fam', default='deg,hess,tq'); ap.add_argument('--tol', type=float, default=1e-11); ap.add_argument('--resolve', action='store_true'); ap.add_argument('--ns', default=''); ap.add_argument('--part', type=int, default=10**9)
a = ap.parse_args(); mu = F(a.mu); box = {4: tuple(map(F, a.r4.split(',')))}
for t in a.box.split(';'):
    if t: k, lo, hi = t.split(':'); box[int(k)] = (F(lo), F(hi))
p = dict(mu=float(mu), R=a.R, K=a.K, win=a.win, A=a.A, Amin=a.Amin, pgw=range(a.pgw + 1), vw=range(a.vw + 1), ct=range(a.ct + 1), fam=a.fam.split(','), box={k: (float(l), float(h)) for k, (l, h) in box.items()}, threads=a.threads)
M = fsdp.build(p); pk = f'runs/{a.name}.pkl'
if a.resolve or not os.path.exists(pk):
    res, sol, wt = fsdp.solve(M, p); z = np.array(sol.z); pickle.dump((vars(a), res, z), open(pk, 'wb'))
else: old, res, z = pickle.load(open(pk, 'rb'))
print(res['status'], 's', res['s'], 'N', res['N'], 'blocks', len(M.blocks))
# hypotheses (alpha, beta, k+32): 0 <= alpha + beta R_k
hyps, hname = [], {}
def hyp(nm, al, be, k):
    al, be = F(al), F(be); d = math.lcm(al.denominator, be.denominator); hname[nm] = (len(hyps), d); hyps.append((int(al * d), int(be * d), k + 32))
for k in range(1, a.R + 1):
    if k in box:
        lo, hi = box[k]
        hyp('R%d-%g' % (k, float(lo)) if lo > 0 else 'R%d' % k, -lo, 1, k); hyp('%g-R%d' % (float(hi), k), hi, -1, k)
    else: hyp('R%d' % k, 0, 1, k); hyp('1-R%d' % k, 1, -1, k)
E_ = len(M.eqs); S_ = len(M.scal); N = len(M.names); B2 = 1 << a.bits
items = []   # ('gram', facs, blk, feats, rows of ints)
q_ = mu.denominator; p_ = mu.numerator
SC = {'pg': 1, 'deg': q_, 'hess': 2, 'edge': 2, 'compl': 2}
def ints(L, scale): return [[int(round(v * B2 / math.sqrt(scale))) for v in row] for row in L]
k0 = E_ + S_ + 2 * N; blk_items = []
def factor(Z, tol):
    """pivoted Cholesky, returns rows (lower triangular in pivot order)"""
    n = len(Z); A = Z.copy(); piv = list(range(n)); L = np.zeros((n, n)); r = 0
    d = np.diag(A).copy(); order = []
    rest = list(range(n))
    for c in range(n):
        j = max(rest, key=lambda i: d[i])
        if d[j] < tol: break
        order.append(j); rest.remove(j)
        L[j, c] = math.sqrt(d[j])
        for i in rest:
            L[i, c] = (Z[i, j] - L[i, :c] @ L[j, :c]) / L[j, c]; d[i] -= L[i, c] ** 2
    r = len(order)
    return order, L[:, :r], [i for i in rest if np.abs(L[i, :r]).max(initial=0) * B2 > 2]
nt = 0
for lab, w, ff, H in M.blocks:
    k = len(ff); d = k * (k + 1) // 2; zz = z[k0:k0 + d]; k0 += d; Z = np.zeros((k, k)); c = 0
    for j in range(k):
        for i in range(j + 1): Z[i, j] = Z[j, i] = zz[c] / (1 if i == j else 2 ** .5); c += 1
    order, L, rest = factor(Z, a.tol)
    if not order: continue
    if lab == 'PG': blk = 'pg'; feats = [tuple(list(f) + [0] * (2 - len(f))) + (0,) for f in ff]
    elif lab in ('deg', 'hess'): blk = lab; feats = [(f[0], 0, f[1]) for f in ff]
    else: blk = ('edge', 'compl')[lab == 'cap1']; feats = [tuple(f) for f in ff]
    sg = w[1] if blk in ('edge', 'compl') else 0
    rows = []
    for t in order + rest:
        v = ints([L[t]], SC[blk])[0]
        while v and v[-1] == 0: v.pop()
        rows.append((feats[t], v))
    items.append(('gram', [], (blk, sg), rows)); nt += sum(len(v) for _, v in rows)
for i, (lab, e) in enumerate(M.scal):
    wt = z[E_ + i]
    if wt < 1e-12: continue
    facs, den, base = [], 1, ('pg', (0, 0, 0))
    for nm in lab.split('*'):
        if nm == 'deg': base = ('deg', (0, 0, 0))
        elif nm.startswith('hess'): base = ('hess', (int(nm[4:]), 0, 0))
        else: j, d = hname[nm]; facs.append(j); den *= d
    items.append(('gram', facs, (base[0], 0), [(base[1], ints([[math.sqrt(wt)]], SC[base[0]] * den)[0])]))
for i, (lab, (k, m), e) in enumerate(M.eqs):
    c = int(round(-z[i] * B2 * B2))
    # e = n(k+1,-1,m) - n(k-1,1,m)
    if c: items.append(('torque', k, m, c))
# ---- exact check (independent port of the Lean checker; scale 2^(2 bits))
acc = defaultdict(int); can = fsdp.canon; tot = 0
def xk(m): return can('x', m)
def nk(x, y, m): return can('n', (x, y), m)
def ent(blk, sg, f, g, e):
    if blk == 'pg': return [(1, xk(e + (-f[0], -f[1], g[0], g[1])))]
    m = e + (-f[2], g[2])
    if blk == 'deg': D = g[0] - f[0]; return [(q_, nk(D, 0, m)), (-p_, xk(m + (D,)))]
    if blk == 'hess': D = g[0] - f[0]; return [(1, nk(D + 1, -1, m)), (1, nk(D - 1, 1, m)), (-1, nk(-f[0] + 1, g[0] - 1, m)), (-1, nk(-f[0] - 1, g[0] + 1, m))]
    n1, n2 = nk(g[0] - f[0], g[1] - f[1], m), nk(g[1] - f[0], g[0] - f[1], m)
    if blk == 'edge': return [(1, n1), (sg, n2)]
    return [(1, xk(m + (g[0] - f[0], g[1] - f[1]))), (sg, xk(m + (g[1] - f[0], g[0] - f[1]))), (-1, n1), (-sg, n2)]
def addto(acc, it):
    n = 0
    if it[0] == 'torque':
        _, k, m, c = it; acc[nk(k + 1, -1, m)] += c; acc[nk(k - 1, 1, m)] -= c; return 2
    _, facs, (blk, sg), rows = it; ex = [(1, ())]
    for j in facs: al, be, k = hyps[j]; ex = [(al * c, e) for c, e in ex] + [(be * c, e + (k - 32, 32 - k)) for c, e in ex]
    for i, (f, u) in enumerate(rows):
        for j in range(i, len(rows)):
            g, w = rows[j]; zz = sum(x * y for x, y in zip(u, w)) * (1 if i == j else 2)
            for c, e in ex:
                for c2, key in ent(blk, sg, f, g, e): acc[key] += zz * c * c2; n += 1
    return n
parts = []; cur = None
for it in items:
    if cur is None or cur[2] >= a.part: cur = [[], defaultdict(int), 0]; parts.append(cur)
    cur[0].append(it); cur[2] += addto(cur[1], it)
ninc = sum(c[2] for c in parts)
for c in parts:
    for k, v in c[1].items(): acc[k] += v
const = acc.pop(('x', ()), 0); bound = const + sum(abs(v) for v in acc.values())
print('exact: const %.4e  residual %.3e  bound %.4e' % (const / B2**2, (bound - const) / B2**2, bound / B2**2), '| items', len(items), 'rows', sum(len(i[3]) for i in items if i[0] == 'gram'), 'ints', nt, 'insertions', ninc, 'coords', len(acc), 'OK' if bound < 0 else 'FAIL')
# ---- Lean
def pack(v): return sum((x + (1 << 63)) << (64 * i) for i, x in enumerate(v))
def lblk(b):
    blk, sg = b
    return {'pg': '.pg', 'deg': '(.deg %d %d)' % (p_, q_), 'hess': '.hess', 'edge': '(.edge (%d))' % sg, 'compl': '(.compl (%d))' % sg}[blk]
def lean_item(it):
    if it[0] == 'torque': _, k, m, c = it; return '.torque %d [%s] (%d)' % (k + 32, ', '.join(str(v + 32) for v in m), c)
    _, facs, b, rows = it
    return '.gram [%s] %s [%s]' % (', '.join(map(str, facs)), lblk(b), ',\n  '.join('(%d, %d, %d, %d, %d)' % (f[0] + 32, f[1] + 32, f[2] + 32, len(v), pack(v)) for f, v in rows))
ns = a.ns or a.name; OUT = 'lean_out'; os.makedirs(OUT, exist_ok=True)
gen = '/-! Generated by agents/ms_lean/far/certgen.py %s\n   (a far-band certificate; nothing here is trusted). -/\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n' % ' '.join(sys.argv[1:])
hy = 'def hyps : List (Int × Int × Nat) := [%s]\n\n' % ', '.join('(%d, %d, %d)' % h for h in hyps)
def lean_items(its, pre=''):
    out = [lean_item(it) for it in its]; chunks = [out[i:i + 40] for i in range(0, len(out), 40)]; t = ''
    for i, c in enumerate(chunks): t += 'def %sitems%d : List Item := [%s]\n\n' % (pre, i, ',\n '.join(c))
    return t + 'def %sitems : List Item := %s\n\n' % (pre, ' ++ '.join('%sitems%d' % (pre, i) for i in range(len(chunks))))
if len(parts) == 1:
    src = 'import Kuramoto.Far.Checker\n\n' + gen + 'namespace Kuramoto.Far.%s\n\n' % ns + hy + lean_items(items)
    src += 'theorem ok : check %d %d hyps items = true := by decide +kernel\n\nend Kuramoto.Far.%s\n' % (p_, q_, ns)
    open(f'{OUT}/{ns}.lean', 'w').write(src); print('wrote', len(src), 'bytes')
else:
    T_ = int(re.search(r'def primeTable : Nat := (\d+)', open(os.environ['FAR_CHECKER_LEAN']).read()).group(1))
    P_ = lambda i: (T_ >> (9 * i)) % 512
    def key(nm):
        m = math.prod(P_(v + 32) for v in nm[-1]); mb = math.prod(P_(32 - v) for v in nm[-1])
        if nm[0] == 'x': return min(m * 2, mb * 2)
        x, y = nm[1][0] + 32, nm[1][1] + 32; raw = lambda x, y, m: (m * 16384 + (x * 128 + y)) * 2 + 1
        return min(raw(x, y, m), raw(y, x, m), raw(64 - x, 64 - y, mb), raw(64 - y, 64 - x, mb))
    Ls = []; rd = 1 << a.bits; tot = defaultdict(int)
    for its, ac, n in parts:
        L = {}; c0 = ac.get(('x', ()), 0)
        for k, v in ac.items():
            if k != ('x', ()): w = (2 * v + rd) // (2 * rd) * rd; L[k] = w; c0 += abs(v - w)
        L[('x', ())] = -((-c0) // rd) * rd; Ls.append({k: v for k, v in L.items() if v})
        for k, v in L.items(): tot[k] += v
    fb = tot.pop(('x', ())) + sum(map(abs, tot.values())); print('parts', len(parts), [c[2] for c in parts], 'final bound %.4e' % (fb / B2**2), 'OK' if fb < 0 else 'FAIL')
    base = 'import Kuramoto.Far.Parts\n\n' + gen + 'namespace Kuramoto.Far.%s\n\n' % ns + hy
    for i, L in enumerate(Ls):
        e = ['(%d, %d)' % (v, key(k)) for k, v in L.items()]; ch = [e[j:j + 50] for j in range(0, len(e), 50)]
        for j, c in enumerate(ch): base += 'def L%d_%d : List (Int × Nat) := [%s]\n\n' % (i, j, ', '.join(c))
        base += 'def L%d : List (Int × Nat) := %s\n\n' % (i, ' ++ '.join('L%d_%d' % (i, j) for j in range(len(ch))))
    base += 'def Ls : List (List (Int × Nat)) := [%s]\n\ntheorem sum_ok : checkSum Ls = true := by decide +kernel\n\nend Kuramoto.Far.%s\n' % (', '.join('L%d' % i for i in range(len(Ls))), ns)
    open(f'{OUT}/{ns}Base.lean', 'w').write(base)
    allf = ''.join('import Kuramoto.Far.%sPart%d\n' % (ns, i) for i in range(len(Ls)))
    for i, (its, ac, n) in enumerate(parts):
        src = 'import Kuramoto.Far.%sBase\n\n' % ns + gen + 'namespace Kuramoto.Far.%s\n\n' % ns + lean_items(its, 'p%d_' % i)
        src += 'theorem part%d_ok : checkPart %d %d hyps L%d p%d_items = true := by decide +kernel\n\nend Kuramoto.Far.%s\n' % (i, p_, q_, i, i, ns)
        open(f'{OUT}/{ns}Part{i}.lean', 'w').write(src)
    allf += '\nnamespace Kuramoto.Far.%s\n\ntheorem parts_ok : ∀ L ∈ Ls, ∃ items, checkPart %d %d hyps L items = true := by\n  intro L hL\n  simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hL\n' % (ns, p_, q_)
    allf += '  rcases hL with %s\n' % ' | '.join(['rfl'] * len(Ls)) + ''.join('  · exact ⟨_, part%d_ok⟩\n' % i for i in range(len(Ls))) + '\nend Kuramoto.Far.%s\n' % ns
    open(f'{OUT}/{ns}.lean', 'w').write(allf); print('wrote parts')
