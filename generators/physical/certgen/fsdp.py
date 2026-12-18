#!/usr/bin/env python3
"""Minimal far relaxation from scratch: only families with a one-line proof.
Coordinates: ('x', marks), ('n', (a,b), marks) real parts of rotation-invariant moments.
min s  s.t. every Gram block + s I >= 0, equalities, |coordinate| <= 1.   s* > 0: band excluded (float)."""
import sys, os, time, json, itertools, argparse
import numpy as np, scipy.sparse as sp
def canon(kind, *a):
    if kind == 'x':
        m = tuple(sorted(v for v in a[0] if v)); m2 = tuple(sorted(-v for v in m))
        return ('x', max(m, m2))
    (p, q), m = a
    c = (tuple(sorted((p, q))), tuple(sorted(v for v in m if v))); d = (tuple(sorted((-p, -q))), tuple(sorted(-v for v in m if v)))
    return ('n',) + max(c, d)
class Model:
    def __init__(s): s.names = {}; s.blocks = []; s.eqs = []; s.scal = []
    def idx(s, nm):
        if nm == ('x', ()): return -1
        return s.names.setdefault(nm, len(s.names))
    def lin(s, *terms):
        out = {}
        for c, nm in terms:
            i = s.idx(nm); out[i] = out.get(i, 0) + c
        return {i: c for i, c in out.items() if abs(c) > 1e-15}
    def x(s, *m): return canon('x', m)
    def n(s, a, b, *m): return canon('n', (a, b), m)
def build(p):
    M = Model(); x, n, lin = M.x, M.n, M.lin; mu = p['mu']
    # phase Grams: features = sets of <= pgm marks of weight w
    mk = [v for v in range(-p['R'], p['R'] + 1) if v]
    for w in p['pgw']:
        ff = [(a,) for a in mk if a == w] + [(a, b) for a, b in itertools.combinations_with_replacement(mk, 2) if a + b == w] + ([()] if w == 0 else [])
        if len(ff) > 0: M.blocks.append(('PG', w, ff, [[lin((1, x(*f, *[-v for v in g]))) for g in ff] for f in ff]))
    # vertex features z^k rho_r, k + r = w
    for w in p['vw']:
        ks = [k for k in range(-p['K'], p['K'] + 1) if abs(w - k) <= p['R']]
        for st in range(0, max(1, len(ks) - p['win'] + 1)):
            ff = [(k, w - k) for k in ks[st:st + p['win']]]
            if 'deg' in p['fam']: M.blocks.append(('deg', w, ff, [[lin((1, n(l - k, 0, -r, t)), (-mu, x(l - k, -r, t))) for l, t in ff] for k, r in ff]))
            fh = [f for f in ff if f[0]]
            if 'hess' in p['fam'] and fh: M.blocks.append(('hess', w, fh, [[lin((.5, n(l - k + 1, -1, -r, t)), (.5, n(l - k - 1, 1, -r, t)), (-.5, n(-k + 1, l - 1, -r, t)), (-.5, n(-k - 1, l + 1, -r, t))) for l, t in fh] for k, r in fh]))
            if 'diag' in p['fam']: M.blocks.append(('diag', w, ff, [[lin((.5, n(l - k + 1, -1, -r, t)), (.5, n(l - k - 1, 1, -r, t))) for l, t in ff] for k, r in ff]))
    # edge / complement
    for tot in p['ct']:
        for par in (1, -1):
            sel = [(a, b, tot - a - b) for a in range(p['Amin'], p['A'] + 1) for b in range(a, p['A'] + 1) if (a < b or par == 1) and abs(tot - a - b) <= p['R']]
            if not sel: continue
            def ent(f, g, comp):
                out = []
                for c, (a, b) in ((.5, g[:2]), (.5 * par, (g[1], g[0]))):
                    mm = (-f[2], g[2]); d = (a - f[0], b - f[1])
                    if comp: out += [(c, x(*d, *mm)), (-c, n(*d, *mm))]
                    else: out += [(c, n(*d, *mm))]
                return lin(*out)
            for comp in (0, 1): M.blocks.append(('cap1' if comp else 'cap0', (tot, par), sel, [[ent(f, g, comp) for g in sel] for f in sel]))
    # torque  n(k+1,-1,m) = n(k-1,1,m) for all marks multisets present
    changed = True
    if 'tq' in p['fam']:
        done = set()
        for nm in list(M.names):
            if nm[0] != 'n': continue
            for sg in (1, -1):
                for (a, b) in (nm[1], nm[1][::-1]):
                    for (a, b, m) in ((sg * a, sg * b, tuple(sg * v for v in nm[2])),):
                        if b == -1: k = a - 1
                        elif b == 1: k = a + 1
                        else: continue
                        key = (k, m) if (k, m) >= (-k, tuple(sorted(-v for v in m))) else (-k, tuple(sorted(-v for v in m)))
                        if key in done: continue
                        done.add(key); e1, e2 = n(k + 1, -1, *m), n(k - 1, 1, *m)
                        if e1 in M.names and e2 in M.names and e1 != e2: M.eqs.append(('tq', key, lin((1, e1), (-1, e2))))
    # interval boxes on R_k:  factors (R_k - lo), (hi - R_k); products with each other, with R_j, 1 - R_j and the degree scalar
    def mul(e1, e2):
        out = {}
        for m1, c1 in e1.items():
            for m2, c2 in e2.items():
                key = (m1[0] + m2[0], m1[1] or m2[1]); assert not (m1[1] and m2[1]); out[key] = out.get(key, 0) + c1 * c2
        return out
    def add_(*es):
        out = {}
        for e in es:
            for m, c in e.items(): out[m] = out.get(m, 0) + c
        return out
    R_ = lambda k: {((-k, k), None): 1.}
    one = {((), None): 1.}
    facs = []
    for k, (lo, hi) in p['box'].items():
        if lo > 0: facs.append(('R%d-%g' % (k, lo), {**R_(k), ((), None): -lo}))
        else: facs.append(('R%d' % k, R_(k)))
        facs.append(('%g-R%d' % (hi, k), {((-k, k), None): -1., ((), None): hi}))
    oth = [('R%d' % k, R_(k)) for k in range(1, p['R'] + 1) if k not in p['box']] + [('1-R%d' % k, {((), None): 1., ((-k, k), None): -1.}) for k in range(1, p['R'] + 1) if k not in p['box']]
    dg = [('deg', {((), (0, 0)): 1., ((), None): -mu})] + [('hess%d' % k, add_({((), (1, -1)): 1.}, {((), (k - 1, 1 - k)): -.5}, {((), (k + 1, -k - 1)): -.5})) for k in range(1, p['K'] + 1)]
    def put(lab, e):
        tm = [(c, x(*m) if nn is None else n(*nn, *m)) for (m, nn), c in e.items()]
        if all(t == ('x', ()) or t in M.names for _, t in tm):
            l = lin(*tm)
            if l: M.scal.append((lab, l))
    for lab, e in facs: put(lab, e)
    for (l1, e1), (l2, e2) in itertools.combinations_with_replacement(facs, 2): put(l1 + '*' + l2, mul(e1, e2))
    for l1, e1 in facs:
        for l2, e2 in oth + dg: put(l1 + '*' + l2, mul(e1, e2))
    for l1, e1 in oth:
        for l2, e2 in dg: put(l1 + '*' + l2, mul(e1, e2))
    for (l1, e1), (l2, e2) in itertools.combinations_with_replacement(oth, 2): put(l1 + '*' + l2, mul(e1, e2))
    return M
def solve(M, p):
    import clarabel
    N = len(M.names); S = N  # last var s
    rows, cols, vals, b, cones = [], [], [], [], []; r0 = 0
    def add(row, sign_s, extra_scale=1.0):
        pass
    # zero cone
    for lab, key, e in M.eqs:
        for i, c in e.items():
            if i >= 0: rows.append(r0); cols.append(i); vals.append(c)
        b.append(-e.get(-1, 0)); r0 += 1
    cones.append(clarabel.ZeroConeT(r0)) if r0 else None
    st = r0
    for lab, e in M.scal:   # e(v) >= -? scalar: slack = e(v) + s
        for i, c in e.items():
            if i >= 0: rows.append(r0); cols.append(i); vals.append(-c)
        rows.append(r0); cols.append(S); vals.append(-1.0); b.append(e.get(-1, 0)); r0 += 1
    for i in range(N):
        for sg in (1, -1): rows.append(r0); cols.append(i); vals.append(sg); b.append(1.0); r0 += 1
    cones.append(clarabel.NonnegativeConeT(r0 - st)); rt2 = 2 ** .5
    for lab, w, ff, H in M.blocks:
        k = len(ff)
        for j in range(k):
            for i in range(j + 1):
                f = 1.0 if i == j else rt2
                for c_i, c in H[i][j].items():
                    if c_i >= 0: rows.append(r0); cols.append(c_i); vals.append(-c * f)
                if i == j: rows.append(r0); cols.append(S); vals.append(-1.0)
                b.append(H[i][j].get(-1, 0) * f); r0 += 1
        cones.append(clarabel.PSDTriangleConeT(k))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r0, N + 1)); q = np.zeros(N + 1); q[S] = 1
    st = clarabel.DefaultSettings(); st.verbose = p.get('verbose', False); st.max_threads = p.get('threads', 2); st.max_iter = 200; st.time_limit = p.get('tl', 1500)
    t = time.time(); sol = clarabel.DefaultSolver(sp.csc_matrix((N + 1, N + 1)), q, A, np.array(b), cones, st).solve()
    z = np.array(sol.z); wt = {}; k0 = len(M.eqs) + len(M.scal) + 2 * N
    wt.update({('scal', M.scal[i][0]): float(z[len(M.eqs) + i]) for i in range(len(M.scal))}); w = dict(scal=float(z[len(M.eqs):len(M.eqs) + len(M.scal)].sum()), box=float(z[len(M.eqs) + len(M.scal):k0].sum()))
    for lab, ww, ff, H in M.blocks:
        k = len(ff); d = k * (k + 1) // 2; zz = z[k0:k0 + d]; k0 += d
        tr = sum(zz[j * (j + 1) // 2 + j] for j in range(k)); w[lab] = w.get(lab, 0) + tr; wt[lab, ww, str(ff[0])] = tr
    return dict(status=str(sol.status), s=float(sol.x[N]), dual=float(sol.obj_val_dual), time=time.time() - t, N=N, rows=r0, w=w), sol, wt
if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--mu', type=float, default=.6929); ap.add_argument('--d4', default='.7,.784'); ap.add_argument('--R', type=int, default=8); ap.add_argument('--K', type=int, default=7)
    ap.add_argument('--win', type=int, default=8); ap.add_argument('--A', type=int, default=8); ap.add_argument('--Amin', type=int, default=0); ap.add_argument('--pgw', type=int, default=16); ap.add_argument('--vw', type=int, default=8)
    ap.add_argument('--ct', type=int, default=8); ap.add_argument('--box', default=''); ap.add_argument('--fam', default='deg,hess,tq'); ap.add_argument('--verbose', action='store_true'); ap.add_argument('--threads', type=int, default=2)
    a = ap.parse_args(); d = [float(v) for v in a.d4.split(',')]
    p = dict(mu=a.mu, R=a.R, K=a.K, win=a.win, A=a.A, Amin=a.Amin, pgw=range(0, a.pgw + 1), vw=range(0, a.vw + 1), ct=range(0, a.ct + 1), fam=a.fam.split(','), box={4: (1 - d[1], 1 - d[0]), **{int(t.split(':')[0]): (float(t.split(':')[1]), float(t.split(':')[2])) for t in a.box.split(';') if t}}, verbose=a.verbose, threads=a.threads)
    t = time.time(); M = build(p); print('built', len(M.names), 'names', len(M.blocks), 'blocks max', max(len(b[2]) for b in M.blocks), len(M.eqs), 'eq', '%.1fs' % (time.time() - t), flush=True)
    res, sol, wt = solve(M, p); print(vars(a)); print(json.dumps(res)); print([(k, round(v, 5)) for k, v in sorted(wt.items(), key=lambda t: -t[1])[:30]])
