"""Turn a plan of tplan3.py into Lean.

Usage: python3 gen3.py NAME PLAN.pkl
Writes Cgt/Sum/Gen/NAME.lean: one lemma per claim of the plan (inner nodes, splits and library
leaves, the leaves proved by the one-frog theorem and the lemmas of Cgt/Sum/Gen/T3{Pure,Dead,
Upper,Lower}). The root is the last lemma. Plans that use the induction hypothesis (IH) are not
supported yet.
"""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tplan3 as t3

SIMP_L = '[lmovesR, lmovesAux, moveAt, leftPartRev, rightPart]'
SIMP_R = '[rmovesR, mirrorRL, Cell.swap, lmovesR, lmovesAux, moveAt, leftPartRev, rightPart]'
VN = ['x', 'y', 'z', 'w', 'u', 'v']

def ln(v, c, names):
    if v is None: return str(c)
    return f'{names[v]} + {c}' if c else names[v]
def rl(t, names):
    cell = {'T': 'T', 'F': 'F', '.': 'E'}
    return '[' + ', '.join(f'({cell[ch]}, {ln(v, c, names)})' for ch, v, c in t) + ']'
def form(e, names):
    co, k = e; s = ''
    for i, a in enumerate(co):
        if not a: continue
        term = f'({names[i]} : Int)' if abs(a) == 1 else f'{abs(a)} * ({names[i]} : Int)'
        s += (' + ' if a > 0 else ' - ') + term if s else ('' if a > 0 else '-') + term
    if not s: return f'({k} : Int)'
    return s + (f' + {k}' if k > 0 else f' - {-k}' if k < 0 else '')
def fn(kind): return 'starZ' if kind == 'star' else 'zint'

class Gen:
    def __init__(self, name):
        self.name = name; self.names = {}; self.plans = {}; self.order = []; self.n = 0
    def visit(self, node):
        key, p = node
        if key in self.plans: return
        if p[0] == 'IH': raise SystemExit('plans with IH are not supported yet')
        self.plans[key] = p
        for ch in t3.children(p): self.visit(ch)
        self.n += 1; self.names[key] = f'{self.name}_c{self.n}'; self.order.append(key)

    def binders(self, key):
        t, kind, b, conds = key
        s = ''.join(f' ({VN[i]} : Nat)' for i in range(t3.nvars(t)))
        s += ''.join(f' (h{i} : {form(e, VN)} < 0)' for i, e in enumerate(conds))
        return s
    def statement(self, key):
        t, kind, b, conds = key
        return f'theorem {self.names[key]}{self.binders(key)} :\n    le (VR {rl(t, VN)}) ({fn(kind)} ({form(b, VN)}))'
    def call(self, key, args):
        """The lemma of `key` applied to the variable expressions `args`; hypotheses by omega."""
        t, kind, b, conds = key
        s = self.names[key] + ''.join(f' ({a})' for a in args)
        s += ' (by omega)' * len(conds)
        return s
    def cast(self, key, args):
        return f'VR_cast ({self.call(key, args)}) (by first | rfl | simp) (congrArg {fn(key[1])} (by omega))'

    def proof(self, key):
        t, kind, b, conds = key; p = self.plans[key]; nv = t3.nvars(t); ids = [VN[i] for i in range(nv)]
        rule = p[0]
        if rule == 'EMPTY': return ['  exfalso; omega']
        if rule == 'XSPLIT':
            i, (c0, c1) = p[1], p[2]
            v = t[i][1]; rest = [VN[j] for j in range(nv) if j != v]
            return [f'  cases {VN[v]} with',
                    f'  | zero => exact {self.cast(c0[0], rest)}',
                    f'  | succ {VN[v]} => exact {self.cast(c1[0], ids)}']
        if rule == 'BR':
            i, j, X, Y = p[1], p[2], p[3][0], p[4][0]
            ch, v, c = t[i]
            Xt = t[:i] + ((('F', None, j),) if j else ()); Yt = ((('F', None, c - 2 - j),) if c - 2 - j else ()) + t[i+1:]
            vx = [VN[w] for _, w, _ in Xt if w is not None]; vy = [VN[w] for _, w, _ in Yt if w is not None]
            return [f'  exact VR_split (RX := {rl(Xt, VN)}) (RY := {rl(Yt, VN)})',
                    f'    (by simp [List.replicate_succ]) ({self.call(X, vx)}) ({self.call(Y, vy)}) (by omega)']
        if rule == 'GEN':
            i, z0, child = p[1], p[2], p[3][0]
            # the child's variables in order of appearance: the new block's is z0
            u = t[:i] + (('X', 'new', 0),) + t[i+1:]
            args = []
            for (chh, w, c) in u:
                if w == 'new': args.append(str(z0))
                elif w is not None and VN[w] not in args: args.append(VN[w])
            return [f'  exact VR_le_zint_mono ({self.cast(child, args)}) (by omega)']
        if rule == 'STRIP':
            side, i, child = p[1], p[2], p[3][0]
            if side == 'R': kept, run, S = t[:i], t[i], t[i+1:]
            else: kept, run, S = t[i+1:], t[i], t[:i]
            rest = [VN[w] for _, w, _ in kept if w is not None]
            lem = 'VR_le_strip_suffix' if side == 'R' else 'VR_le_strip_prefix'
            h = (f'{lem} (S := {rl(S, VN)}) (k := {ln(run[1], run[2], VN)}) '
                 f'(by first | (left; omega) | (right; rfl)) (by simp [expand, List.mem_replicate]) '
                 f'({self.call(child, rest)})')
            if kind == 'star': return [f'  exact VR_cast ({h}) (by simp) (congrArg starZ (by omega))']
            return [f'  exact VR_le_zint_mono (VR_cast ({h}) (by simp) rfl) (by omega)']
        if rule == 'NORM':
            i, d, child = p[1], p[2], p[3][0]
            v = t[i][1]
            args = [f'{VN[w]} + {d}' if w == v else VN[w] for w in range(nv)]
            return [f'  exact {self.cast(child, args)}']
        if rule == 'NODE':
            steps, ropt = p[1], p[2]; L = []
            L.append(f'  apply {"VR_le_starZ" if kind == "star" else "VR_le_zint"} (by simp [maxB, okFrom])')
            L.append('  · intro X hX')
            L.append(f'    simp {SIMP_L} at hX')
            if len(steps) == 1: L.append('    subst hX')
            elif len(steps) > 1: L.append('    rcases hX with ' + ' | '.join(['rfl'] * len(steps)))
            for st in steps:
                pre = '    · ' if len(steps) > 1 else '    '
                if st[0] == 'direct':
                    L.append(f'{pre}exact Or.inl ({self.cast(st[2][0], ids)})')
                else:
                    L.append(f'{pre}exact Or.inr ⟨{rl(st[2], VN)}, by simp {SIMP_R}, {self.cast(st[3][0], ids)}⟩')
            if kind == 'star':
                r, child = ropt
                L.append(f'  · exact ⟨{rl(r, VN)}, by simp {SIMP_R}, {self.cast(child[0], ids)}⟩')
            elif ropt:
                r, child = ropt
                L.append('  · intro hneg')
                L.append(f'    exact ⟨{rl(r, VN)}, by simp {SIMP_R}, {self.cast(child[0], ids)}⟩')
            else:
                L.append('  · intro hneg; exfalso; omega')
            return L
        return self.leaf(key, p)

    # ------------------------------------------------------------ library leaves
    def cells(self, t, rev=False):
        """A Lean list expression for the cells of t (as Cell lists)."""
        cell = {'T': 'T', 'F': 'F', '.': 'E'}; parts = []
        for ch, v, c in t:
            parts.append(f'List.replicate ({ln(v, c, VN)}) {cell[ch]}' if v is not None else '[' + ', '.join([cell[ch]] * c) + ']')
        return ' ++ '.join(parts) if parts else '[]'
    def bools(self, runs):
        """runs (cells T or E, in the order wanted) as a Lean List Bool expression."""
        parts = []
        for ch, v, c in runs:
            b = 'true' if ch == 'T' else 'false'
            parts.append(f'List.replicate ({ln(v, c, VN)}) {b}' if v is not None else '[' + ', '.join([b] * c) + ']')
        return ' ++ '.join(parts) if parts else '[]'
    def onefrog(self, t):
        f = next(i for i, r in enumerate(t) if r[0] == 'F')
        left = [r for r in reversed(t[:f])]; right = list(t[f+1:])
        return self.bools(left), self.bools(right)
    def leaf(self, key, p):
        t, kind, b, conds = key; R = rl(t, VN)
        if p[0] == 'PURE':
            if t3.count(t, 'F') == 0: return ['  pure_noF']
            return ['  pure_noT']
        if p[0] == 'DEAD':
            f = next(i for i, r in enumerate(t) if r[0] == 'F')
            # ... T T F B: the run before the frog has >= 2 toads; A = everything before those two
            ch, v, c = t[f-1]
            A = t[:f-1] + ((('T', v, c - 2),) if (v is not None or c > 2) else ())
            return [f'  refine VR_le_of_dead ({self.cells(A)}) ({self.cells(t[f+1:])}) ?_ ?_ ?_ ?_',
                    '  · simp [expand, List.replicate_succ]', '  · simp', '  · simp',
                    '  · (try dead_simp) <;> (try omega)']
        if p[0] == 'T1U':
            L, B = self.onefrog(t); u = p[1]
            nh = {'u0': 1, 'u1': 2, 'u4': 3, 'u6': 4}[u]
            hs = ' ?_' * nh
            return [f'  have h : expand {R} = pos ({L}) ({B}) := by pos_simp',
                    f'  refine VR_le_of_pos h ((upper_all _ _).{u}{hs}) ?_ <;> of_stat']
        if p[0] == 'T1L':
            m = t3.mirror(t); L, B = self.onefrog(m)
            if p[1] == 'lower0':
                return [f'  refine VR_le_of_mirror (L := {L}) (B := {B}) (n := ({form((tuple(-a for a in b[0]), -b[1]), VN)}).toNat) (by mir_simp)',
                        '    (int_le_V_of_le_phi ?_) (by omega) <;> of_stat']
            lem = {'lower1': 'lower1', 'lower2': 'lower2'}[p[1]]
            return [f'  refine VR_le_of_mirror (L := {L}) (B := {B}) (n := ({form((tuple(-a for a in b[0]), -b[1]), VN)}).toNat) (by mir_simp)',
                    f'    ({lem} ?_ ?_ ?_) (by omega) <;> of_stat']
        if p[0] in ('NEED', 'HAND'): return ['  sorry']
        raise SystemExit(f'unknown leaf {p}')

HEADER = '''module

public import Cgt.Sum.Gen.T3Pure
public import Cgt.Sum.Gen.T3Dead
public import Cgt.Sum.Gen.T3Upper
public import Cgt.Sum.Gen.T3Lower
public import Cgt.Sum.Strip

@[expose] public section

/-! Generated by `tools/sum/gen3.py` from a plan of `tools/sum/tplan3.py`: the plan `{name}`. -/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Cgt
namespace Col
open Cell TF Game OneFrog

local macro "pure_simp" : tactic =>
  `(tactic| simp [expand, mirror_append, mirror_replicate, Cell.swap, toadMoves_append,
      countE_append, countE_replicate_E, countE_replicate_T, countE_replicate_F,
      toadMoves_replicate_T, toadMoves_replicate_E, countT_replicate_T, countT_replicate_E,
      toadMoves, countE, countT, Nat.add_mul, Nat.mul_add])
local macro "pure_noF" : tactic =>
  `(tactic| (refine VR_le_of_noF (by simp [expand]) ?_; (try pure_simp) <;> (try omega)))
local macro "pure_noT" : tactic =>
  `(tactic| (refine VR_le_of_noT (by simp [expand]) ?_; (try pure_simp) <;> (try omega)))
local macro "dead_simp" : tactic =>
  `(tactic| simp [expand, List.replicate_succ, toadMoves_append,
      countE_append, countE_replicate_E, countE_replicate_T,
      toadMoves_replicate_T, toadMoves_replicate_E, countT_replicate_T, countT_replicate_E,
      toadMoves, countE, countT, Nat.add_mul, Nat.mul_add])
local macro "pos_simp" : tactic =>
  `(tactic| simp [expand, pos, cell, List.map_append, List.map_replicate, List.reverse_append,
      List.reverse_replicate])
local macro "mir_simp" : tactic =>
  `(tactic| simp [expand, mirror_append, mirror_replicate, Cell.swap, pos, cell, List.map_append,
      List.map_replicate, List.reverse_append, List.reverse_replicate])
local macro "stat_simp" : tactic =>
  `(tactic| simp [room, phi, cT, cE, invL, invB, gap, behind, cT_append, cE_append,
      cT_replicate_true, cE_replicate_true, cT_replicate_false, cE_replicate_false,
      invL_replicate_true, gap_replicate_true, behind_replicate_true, List.replicate_succ])
local macro "of_stat" : tactic =>
  `(tactic| first
    | (stat_simp; done)
    | (stat_simp; omega)
    | omega
    | (left; stat_simp; omega)
    | (right; constructor <;> (stat_simp; omega))
    | (right; stat_simp; omega))
'''

def main():
    name, path = sys.argv[1], sys.argv[2]
    root = pickle.load(open(path, 'rb'))
    g = Gen(name); g.visit(root)
    out = [HEADER.replace('{name}', name)]
    for key in g.order:
        out.append(f'/-- {g.plans[key][0]}: `{t3.show(key)}` -/\n' + g.statement(key) + ' := by\n' + '\n'.join(g.proof(key)) + '\n')
    out.append('end Col\nend Cgt\n')
    fnm = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Cgt', 'Sum', 'Gen', f'{name}.lean')
    open(fnm, 'w').write('\n'.join(out))
    kinds = {}
    for p in g.plans.values(): kinds[p[0]] = kinds.get(p[0], 0) + 1
    print(f'{len(g.order)} lemmas {kinds}; root {g.names[root[0]]}')

if __name__ == '__main__':
    main()
