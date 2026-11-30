"""Proof plans on run lists with several symbolic lengths (experimental successor of tplan.py).

A template is a tuple of runs (cell, var, c): cell in 'T', 'F', '.'; the run has length c when var
is None, and v + c for the variable v otherwise (v >= 0). Empty runs are always concrete. Variables
are numbered 0, 1, ... in order of first appearance. A claim is (template, kind, bound, conds):
bound = (coeffs, k) is the linear form sum coeffs[i] * v_i + k; kind 'int' means value <= bound,
'star' means value <= {bound | bound}; conds is a tuple of linear forms that are < 0.

Rules (on top of those of tplan.py: NODE, BR, PURE, DEAD, T1U, T1L, NEED):
  XSPLIT  a symbolic run with c <= 1 splits into v = 0 and v = v' + 1, so that every symbolic run
          that takes part in a move has c >= 2 (the Lean simp steps need this);
  GEN     (int claims) a concrete run of >= GK toads (or frogs) that is neither the first nor the
          last run becomes symbolic, (T, z + 2), the bound gaining s * (z - (k - 2)) with s fitted;
  NORM    (int claims) a symbolic middle run (T, z + c) with c > 2 is rewritten as (T, w + 2) with
          w = z + c - 2 (a stronger claim);
  IH      a claim may use itself (induction) if on the way there the end variables (the symbolic
          first toad run and last frog run, the reservoirs) have lost at least one in total.

Usage: python3 tplan3.py 'T:x+6 .:4 F:y+6' star 0      (runs as CELL:LENGTH, LENGTH = N or v+N)
Environment: GRID (3), GK (4), MAXV (3), MAXR (14), NEED=1.
"""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'onefrog'))
from explore import le_int, le_star, ub
import tplan as tp
sys.setrecursionlimit(100000)

GRID = int(os.environ.get('GRID', 3))
GK = int(os.environ.get('GK', 4))
MAXV = int(os.environ.get('MAXV', 3))
MAXR = int(os.environ.get('MAXR', 14))
MAXEXT = int(os.environ.get('MAXEXT', 6))     # how far side conditions may widen the grid
MAXDEPTH = int(os.environ.get('MAXDEPTH', 400))
MAXCONDS = int(os.environ.get('MAXCONDS', 2))
MAXC = int(os.environ.get('MAXC', 18))     # most concrete cells (constants included) in a template
NEED = bool(os.environ.get('NEED'))
IHPOT = bool(os.environ.get('IHPOT'))   # induction on the size of the position (a move on the way), not on the reservoirs
NEED2 = bool(os.environ.get('NEED2'))   # accept two-frog claims with a toad reservoir (and mirror) as placeholders
GREEDY = bool(os.environ.get('GREEDY'))   # take the first option that works, not the cheapest
DEBUGIH = bool(os.environ.get('DEBUGIH'))
BIG = 10**9

# ---------------------------------------------------------------- templates
def nvars(t): return 1 + max([v for _, v, _ in t if v is not None], default=-1)
def canon(t, b, conds):
    """Renumber variables by first appearance; merge adjacent runs of one cell; drop empty runs."""
    runs = []
    for (ch, v, c) in t:
        if v is None and c == 0: continue
        if runs and runs[-1][0] == ch:
            p = runs[-1]
            assert p[1] is None or v is None, 'two symbolic runs merge'
            runs[-1] = (ch, p[1] if p[1] is not None else v, p[2] + c)
        else: runs.append((ch, v, c))
    order = []
    for _, v, _ in runs:
        if v is not None and v not in order: order.append(v)
    ren = {v: i for i, v in enumerate(order)}
    t2 = tuple((ch, None if v is None else ren[v], c) for ch, v, c in runs)
    def rb(e):
        co, k = e
        assert all(co[v] == 0 for v in range(len(co)) if v not in ren), 'bound uses a dropped variable'
        return (tuple(co[v] for v in order), k)
    return t2, rb(b), tuple(sorted(set(rb(e) for e in conds)))

def inst(t, vals):
    return ''.join(ch * (c + (vals[v] if v is not None else 0)) for ch, v, c in t)
def val(e, vals): return sum(a * x for a, x in zip(e[0], vals)) + e[1]
def shift(e, d): return (e[0], e[1] + d)
def grid(t, conds):
    n = nvars(t)
    ext = min(MAXEXT, max([e[1] + 1 for e in conds if any(a < 0 for a in e[0])] + [0]))
    pts = [()]
    for i in range(n):
        pts = [p + (x,) for p in pts for x in range(GRID + 1 + ext)]
    return [p for p in pts if all(val(e, p) < 0 for e in conds)]
def holds(t, kind, b, conds):
    for p in grid(t, conds):
        s = inst(t, p); n = val(b, p)
        if len(s) > 60: return False      # beyond the C++ core (64 cells): not checked, so not accepted
        if not (le_star(s, n) if kind == 'star' else le_int(s, n)): return False
    return True

def length(r): return r[1:]          # (var, c)
def is1(r): return r[1] is None and r[2] == 1
def lmoves(t):
    """Left moves of a template, as Lean's lmovesR computes them (needs symbolic runs with c >= 2)."""
    out = []
    for i, (ch, v, c) in enumerate(t):
        if ch != 'T': continue
        pre = list(t[:i])
        def left(pre):
            if v is None and c == 1:
                if pre and pre[-1][0] == '.': return pre[:-1] + [('.', None, pre[-1][2] + 1)]
                return pre + [('.', None, 1)]
            return pre + [('T', v, c - 1), ('.', None, 1)]
        def right(m, rest):
            if m == 1:
                if rest and rest[0][0] == 'T': return [('T', rest[0][1], rest[0][2] + 1)] + list(rest[1:])
                return [('T', None, 1)] + list(rest)
            return [('T', None, 1), ('.', None, m - 1)] + list(rest)
        if i + 1 < len(t) and t[i+1][0] == '.':
            out.append(tuple(left(pre) + right(t[i+1][2], t[i+2:])))
        elif i + 2 < len(t) and t[i+1][0] == 'F' and is1(t[i+1]) and t[i+2][0] == '.':
            out.append(tuple(left(pre) + [('F', None, 1)] + right(t[i+2][2], t[i+3:])))
    return out
def mirror(t): return tuple(({'T': 'F', 'F': 'T', '.': '.'}[ch], v, c) for ch, v, c in reversed(t))
def rmoves(t): return [mirror(q) for q in lmoves(mirror(t))]

def ends(t):
    """The end variables: of a symbolic first toad run and a symbolic last frog run."""
    e = set()
    if t and t[0][0] == 'T' and t[0][1] is not None: e.add(t[0][1])
    if t and t[-1][0] == 'F' and t[-1][1] is not None: e.add(t[-1][1])
    return e

# ---------------------------------------------------------------- leaves (on instances, as tplan.py)
def count(t, ch): return sum(1 for r in t if r[0] == ch and (r[1] is not None or r[2] > 0))
def ncells(t, ch): return sum(r[2] for r in t if r[0] == ch) + sum(1 for r in t if r[0] == ch and r[1] is not None)
def leaf(t, b, conds):
    ps = grid(t, conds)
    if not ps: return ('EMPTY',)
    if count(t, 'F') == 0 or count(t, 'T') == 0: return ('PURE',)
    oneF = all(r[1] is None for r in t if r[0] == 'F') and sum(r[2] for r in t if r[0] == 'F') == 1
    oneT = all(r[1] is None for r in t if r[0] == 'T') and sum(r[2] for r in t if r[0] == 'T') == 1
    if oneF:
        if all(tp.dead(inst(t, p)) for p in ps): return ('DEAD',)
        names = set()
        for p in ps:
            r = tp.t1_upper(inst(t, p))
            if r is None or r[1] > val(b, p): break
            names.add(r[0])
        else:
            if len(names) == 1: return ('T1U', names.pop())
        return ('NEED',) if NEED else None
    if NEED2:
        twoF = all(r[1] is None for r in t if r[0] == 'F') and sum(r[2] for r in t if r[0] == 'F') == 2
        twoT = all(r[1] is None for r in t if r[0] == 'T') and sum(r[2] for r in t if r[0] == 'T') == 2
        if (twoF and t[0][0] == 'T' and t[0][1] is not None) or (twoT and t[-1][0] == 'F' and t[-1][1] is not None):
            return ('NEED2',)
    if oneT:
        names = set()
        for p in ps:
            r = tp.t1_lower(tp.mirror(inst(t, p)))
            if r is None or r[1] < -val(b, p): break
            names.add(r[0])
        else:
            if len(names) == 1: return ('T1L', names.pop())
        return ('NEED',) if NEED else None
    return None

# ---------------------------------------------------------------- linear fits
def fit(t):
    """A linear upper bound (coeffs, k) of ub on the grid of t, or None."""
    n = nvars(t); pts = grid(t, ())
    f = {p: ub(inst(t, p)) for p in pts}
    co = []
    for i in range(n):
        a = tuple(GRID if j == i else 0 for j in range(n)); a1 = tuple(GRID - 1 if j == i else 0 for j in range(n))
        co.append(f[a] - f[a1])
    co = tuple(co)
    k = max(f[p] - sum(c * x for c, x in zip(co, p)) for p in pts)
    return (co, k)

# ---------------------------------------------------------------- the search
memo = {}
stuck = set()     # claims true on the grid with no plan
cmemo = {}         # results that assume open claims (induction): reused only while still valid
def dmerge(a, b):
    if not a: return b
    if not b: return a
    d = dict(a)
    for k, v in b.items(): d[k] = min(v, d.get(k, v))
    return d
active = {}          # claim -> number of end-variable decreases on the path when it was entered
dec = [0]
stats = {'calls': 0}

def key_of(t, kind, b, conds): return canon(t, b, conds) + (kind,)
def solve(t, kind, b, conds):
    """(cost, plan, deps) for the claim; deps = active claims the plan assumes (induction)."""
    t, b, conds = canon(t, b, conds)
    key = (t, kind, b, conds)
    if key in memo: return memo[key]
    if key in cmemo:
        r = cmemo[key]
        if all(A in active and dec[0] - active[A] + rel >= 1 for A, rel in r[2].items()): return r
    if key in active:
        if dec[0] > active[key]:
            if DEBUGIH and stats.setdefault('ih', 0) < 8:
                stats['ih'] += 1; print('IH', show(key), 'dec', active[key], '->', dec[0], 'depth', len(active), file=sys.stderr)
            return (1, (key, ('IH',)), {key: 0})
        return (BIG, None, {})
    if len(t) > MAXR or nvars(t) > MAXV or sum(c for _, _, c in t) > MAXC or len(conds) > MAXCONDS or len(active) > MAXDEPTH: return (BIG, None, {})
    stats['calls'] += 1
    if stats['calls'] % 2000 == 0: print('progress', stats['calls'], 'memo', len(memo), 'depth', len(active), file=sys.stderr, flush=True)
    active[key] = dec[0]
    try: r = solve1(t, kind, b, conds)
    finally: del active[key]
    if r[0] >= BIG and r[1] != 'FALSE': stuck.add(key)
    if r[1] == 'FALSE': r = (BIG, None, {})
    deps = {A: v for A, v in r[2].items() if A != key}
    r = (r[0], (key, r[1]) if r[1] is not None else None, deps)
    if not deps or r[0] >= BIG: memo[key] = r
    else: cmemo[key] = r
    return r

def msolve(t, kind, b, conds):
    """solve after a move: with IHPOT the position has strictly shrunk (pot decreases)."""
    if not IHPOT: return solve(t, kind, b, conds)
    dec[0] += 1
    try: r = solve(t, kind, b, conds)
    finally: dec[0] -= 1
    return (r[0], r[1], {A: v + 1 for A, v in r[2].items()}) if r[2] else r

def solve_xsplit(t, kind, b, conds, i):
    ch, v, c = t[i]
    n = nvars(t)
    def sub0(e): return (tuple(0 if j == v else a for j, a in enumerate(e[0])), e[1])
    def sub1(e): return (e[0], e[1] + e[0][v])
    t0 = t[:i] + ((ch, None, c),) + t[i+1:]
    t1 = t[:i] + ((ch, v, c + 1),) + t[i+1:]
    parts = [(t0, sub0(b), tuple(map(sub0, conds))), (t1, sub1(b), tuple(map(sub1, conds)))]
    tot = 1; deps = {}; out = []
    for j, (u, bu, cu) in enumerate(parts):
        cu = tuple(e for e in cu if not (all(a == 0 for a in e[0]) and e[1] < 0))
        isend = v in ends(t) and j == 1 and not IHPOT
        if isend: dec[0] += 1
        try: r = solve(u, kind, bu, cu)
        finally:
            if isend: dec[0] -= 1
        if r[0] >= BIG: return (BIG, None, {})
        rd = {A: v + 1 for A, v in r[2].items()} if isend else r[2]
        tot += r[0]; deps = dmerge(deps, rd); out.append(r[1])
    return (tot, ('XSPLIT', i, out), deps)

def strip(t, kind, b, conds):
    """STRIP: a frozen end can be dropped (Cgt/Sum/Strip.lean). A frozen suffix has no empty
    square and starts with a toad run that is the whole suffix or has at least two toads; a frozen
    prefix is its mirror image. Returns (side, index, child claim) or None (longest end first)."""
    def long2(r): return r[2] >= 2
    cands = []
    for i in range(1, len(t)):                       # suffix t[i:], t[i] the toad run
        if t[i][0] == 'T' and all(r[0] != '.' for r in t[i:]) and (i == len(t) - 1 or long2(t[i])):
            cands.append(('R', i, t[:i], t[i:])); break
    for j in range(len(t) - 2, -1, -1):              # prefix t[:j+1], t[j] the frog run
        if t[j][0] == 'F' and all(r[0] != '.' for r in t[:j+1]) and (j == 0 or long2(t[j])):
            cands.append(('L', j, t[j+1:], t[:j+1])); break
    for side, i, u, gone in cands:
        vs = [r[1] for r in gone if r[1] is not None]
        if any(e[0][v] for e in conds for v in vs): continue
        if any(b[0][v] < 0 or (kind == 'star' and b[0][v] != 0) for v in vs): continue
        bu = (tuple(0 if k in vs else x for k, x in enumerate(b[0])), b[1])
        return side, i, (u, bu, conds)
    return None

def solve1(t, kind, b, conds):
    if conds and not grid(t, conds): return (1, ('EMPTY',), {})
    if not holds(t, kind, b, conds): return (BIG, 'FALSE', {})
    st = strip(t, kind, b, conds)
    if st:
        side, i, (u, bu, cu) = st
        r = solve(u, kind, bu, cu)
        return (r[0] + 1, ('STRIP', side, i, r[1]), r[2]) if r[0] < BIG else (BIG, None, {})
    if conds and not grid(t, conds): return (1, ('EMPTY',), {})
    if not holds(t, kind, b, conds): return (BIG, 'FALSE', {})
    best = (BIG, None, {})
    if kind == 'int':
        lf = leaf(t, b, conds)
        if lf and lf[0] not in ('NEED', 'NEED2'): return (1, lf, {})
        if lf: best = (40, lf, {})
        # Blocking Rule at a concrete FF
        for i, (ch, v, c) in enumerate(t):
            if ch != 'F' or v is not None or c < 2: continue
            for j in range(c - 1):
                X = t[:i] + ((('F', None, j),) if j else ()); Y = ((('F', None, c - 2 - j),) if c - 2 - j else ()) + t[i+1:]
                nx = nvars(X)
                Xc, _, _ = canon(X, ((0,) * nvars(t), 0), ()); Yc, _, _ = canon(Y, ((0,) * nvars(t), 0), ())
                if not Xc or not Yc: continue
                fx, fy = fit(Xc), fit(Yc)
                # the variables of X are the first nx of t (X is a prefix); those of Y the rest
                vy = [v for _, v, _ in Y if v is not None]
                co = tuple(fx[0][k] if k < nx else 0 for k in range(nvars(t)))
                co = tuple(co[k] + (fy[0][vy.index(k)] if k in vy else 0) for k in range(nvars(t)))
                if any(a > bb for a, bb in zip(co, b[0])): continue
                if not all(val((co, fx[1] + fy[1]), p) <= val(b, p) for p in grid(t, conds)): continue
                rx = solve(Xc, 'int', fx, ());
                if rx[0] >= BIG: continue
                ry = solve(Yc, 'int', fy, ())
                if ry[0] >= BIG: continue
                tot = rx[0] + ry[0] + 1
                if tot < best[0]: best = (tot, ('BR', i, j, rx[1], ry[1]), dmerge(rx[2], ry[2]))
                if GREEDY: break
            if GREEDY and best[0] < 40: break
        if best[0] <= 3 or (GREEDY and best[0] < 40): return best
    # one-step rule (Lean computes the moves only if every symbolic run has c >= 2: split first)
    split = next((i for i, (ch, v, c) in enumerate(t) if v is not None and c <= 1), None)
    if split is not None:
        r = solve_xsplit(t, kind, b, conds, i=split)
        if r[0] < best[0]: best = r
        total = BIG
    else: total = 1
    steps = []; deps = {}
    for q in (lmoves(t) if total < BIG else []):
        bst = (BIG, None, {})
        r = msolve(q, 'int', shift(b, -1) if kind == 'int' else b, conds)
        if r[0] < bst[0]: bst = (r[0], ('direct', q, r[1]), r[2])
        for rr in (rmoves(q) if not (GREEDY and bst[0] < BIG) else []):
            r = msolve(rr, kind, b, conds)
            if r[0] < bst[0]: bst = (r[0], ('reply', q, rr, r[1]), r[2])
            if GREEDY and bst[0] < BIG: break
        if bst[0] >= BIG: total = BIG; break
        total += bst[0]; steps.append(bst[1]); deps = dmerge(deps, bst[2])
    ropt = None
    if total < BIG:
        if kind == 'star':
            bb = (BIG, None, {})
            for rr in rmoves(t):
                r = msolve(rr, 'int', b, conds)
                if r[0] < bb[0]: bb = (r[0], (rr, r[1]), r[2])
                if GREEDY and bb[0] < BIG: break
            if bb[0] >= BIG: total = BIG
            else: total += bb[0]; ropt = bb[1]; deps = dmerge(deps, bb[2])
        else:
            c2 = tuple(sorted(set(conds + (b,))))
            if grid(t, c2):
                bb = (BIG, None, {})
                for rr in rmoves(t):
                    r = msolve(rr, 'int', shift(b, 1), c2)
                    if r[0] < bb[0]: bb = (r[0], (rr, r[1]), r[2])
                    if GREEDY and bb[0] < BIG: break
                if bb[0] >= BIG: total = BIG
                else: total += bb[0]; ropt = bb[1]; deps = dmerge(deps, bb[2])
    if total < best[0]: best = (total, ('NODE', steps, ropt), deps)
    if split is not None: total = BIG
    if best[0] < BIG or kind != 'int': return best
    # generalisation of middle blocks, and renormalisation of symbolic middle runs
    for i, (ch, v, c) in enumerate(t):
        if i == 0 or i == len(t) - 1 or ch == '.': continue
        if v is None and c >= GK and nvars(t) < MAXV:
            z = nvars(t); z0 = c - 2
            u = t[:i] + ((ch, z, 2),) + t[i+1:]
            # slope of the least bound in z (other variables 0)
            f = [ub(inst(u, tuple([0] * z + [w]))) for w in range(GRID + 1)]
            # first the coefficients of the end variables (so that a drain loop can close as IH)
            cands = [b[0][e] for e in sorted(ends(t))] + [f[-1] - f[-2], 0, 1]
            for s in dict.fromkeys(cands):
                bu = (b[0] + (s,), b[1] - s * z0); cu = tuple((e[0] + (0,), e[1]) for e in conds)
                r = solve(u, 'int', bu, cu)
                if r[0] < BIG:
                    return (r[0] + 1, ('GEN', i, z0, r[1]), r[2])
        if v is not None and c > 2:
            u = t[:i] + ((ch, v, 2),) + t[i+1:]
            d = c - 2      # old v = w - d: the bound in w
            bu = (b[0], b[1] - b[0][v] * d)
            cu = tuple((e[0], e[1] - e[0][v] * d) for e in conds)
            r = solve(u, 'int', bu, cu)
            if r[0] < BIG: return (r[0] + 1, ('NORM', i, d, r[1]), r[2])
    return best

def children(p):
    """The (key, plan) children of a plan."""
    if p[0] == 'XSPLIT': return list(p[2])
    if p[0] in ('GEN', 'NORM'): return [p[3]]
    if p[0] == 'STRIP': return [p[3]]
    if p[0] == 'BR': return [p[3], p[4]]
    if p[0] == 'NODE':
        out = [st[-1] for st in p[1]]
        if p[2]: out.append(p[2][1])
        return out
    return []

def show(key):
    t, kind, b, conds = key
    names = 'xyzuvw'
    def run(r):
        ch, v, c = r
        return ch * c if v is None else f'{ch}^({names[v]}+{c})'
    def form(e):
        s = ' '.join(f'{a:+d}{names[i]}' for i, a in enumerate(e[0]) if a) + f' {e[1]:+d}'
        return s.strip()
    return ' '.join(run(r) for r in t) + f'  {kind} <= {form(b)}' + (f'  if {[form(e) for e in conds]}' if conds else '')

def parse(spec):
    runs = []; names = {}
    for tok in spec.split():
        ch, ln = tok.split(':')
        if '+' in ln:
            vn, c = ln.split('+'); v = names.setdefault(vn, len(names)); runs.append((ch, v, int(c)))
        else: runs.append((ch, None, int(ln)))
    return tuple(runs), len(names)

def main():
    t, n = parse(sys.argv[1]); kind = sys.argv[2]; k = int(sys.argv[3])
    co = tuple(1 if (t[0][1] == i or False) else (-1 if t[-1][1] == i else 0) for i in range(n))
    b = (co, k)
    r = solve(t, kind, b, ())
    print('calls', stats['calls'], 'cost', r[0] if r[0] < BIG else 'NO PLAN')
    if r[0] >= BIG:
        sz = lambda k: (sum(c for _, _, c in k[0]) + nvars(k[0]), len(k[0]))
        print('smallest stuck claims (true on the grid, no plan):')
        for k in sorted(stuck, key=sz)[:int(os.environ.get('SHOWSTUCK', 30))]: print('  ', show(k))
    if r[0] < BIG:
        pickle.dump(r[1], open(os.environ.get('PLANOUT', '/tmp/t3/plan3.pkl'), 'wb'))
        seen = {}; kinds = {}
        def walk(node):
            key, p = node
            kinds[p[0]] = kinds.get(p[0], 0) + 1
            if key in seen: return
            seen[key] = p
            for ch in children(p): walk(ch)
        walk(r[1])
        print('claims', len(seen), kinds)
        for key, p in seen.items():
            if p[0] in ('NEED', 'NEED2', 'GEN', 'NORM'): print('  ', p[0], show(key))

if __name__ == '__main__':
    import threading
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
