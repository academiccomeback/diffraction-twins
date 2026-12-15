"""Render proposed atlas data for independent verification in Lean.

No search coverage or validity assumption is supplied to Lean here.
"""
from collections import defaultdict
import json
from pathlib import Path

from masks import orbit

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'lean' / 'Diffraction' / 'Atlas'


def encode(bits):
    return sum(1 << i for i, c in enumerate(bits) if c == '#')


def shape(s):
    return '⟨' + ','.join(map(str, s)) + '⟩'


def write(name, imports, body):
    text = ''.join('import Diffraction.' + i + '\n' for i in imports)
    text += '\nset_option autoImplicit false\nnamespace Diffraction.Atlas\nopen Enumeration.Manifest\n\n'
    text += body + '\nend Diffraction.Atlas\n'
    (OUT / (name + '.lean')).write_text(text, encoding='utf8', newline='\n')


def natlist(items):
    return '[\n    ' + ',\n    '.join(f'({a},{b})' for a, b in items) + ']'


def tables(data):
    by_shape = defaultdict(list)
    for r in data:
        s = tuple(r['shape'])
        pairs = [(encode(a), encode(b)) for a, b in orbit(s, r['on'], r['off'])]
        assert len(pairs) == r['orbit']
        by_shape[s] += pairs
    body = '/-! All simultaneous orientations. The bit index is x + w(y + h z).\n'
    body += 'The first component is the conducting member. -/\n\n'
    dispatch = 'def atlas (s : Shape) : List (ℕ × ℕ) :=\n'
    for s in sorted(by_shape):
        items = sorted(by_shape[s])
        assert len(items) == len(set(items))
        tag = 'table' + 'x'.join(map(str, s))
        pieces = []
        for i in range(0, len(items), 96):
            part = f'{tag}_{i}'
            pieces.append(part)
            body += f'def {part} : List (ℕ × ℕ) :=\n  {natlist(items[i:i+96])}\n\n'
        body += f'def {tag} := ' + ' ++ '.join(pieces) + '\n\n'
        dispatch += f'  if s = {shape(s)} then {tag} else\n'
    write('Data', ['Enumeration.Manifest'], body + dispatch + '  []\n')



def packing(r):
    """Find one of two vertex-disjoint paths using a split graph."""
    from masks import sites, neighbours
    s = tuple(r["shape"])
    ns = sites(s)
    rank = {p: i for i,p in enumerate(ns)}
    edges = set()
    for i, p in enumerate(ns):
        if r["on"][i] != '#':
            continue
        edges.add((2*i, 2*i+1))
        if p[0] == 0:
            edges.add((-1, 2*i))
        if p[0]+1 == s[0]:
            edges.add((2*i+1, -2))
        for q in neighbours(s)[p]:
            j = rank[q]
            if r["on"][j] == '#':
                edges.add((2*i+1, 2*j))

    def walk(graph):
        adj = defaultdict(list)
        for i,j in sorted(graph):
            adj[i].append(j)
        prev, queue = {-1: None}, [-1]
        for i in queue:
            if i == -2:
                break
            for j in adj[i]:
                if j not in prev:
                    prev[j] = i
                    queue.append(j)
        p, out = -2, set()
        while p != -1:
            out.add((prev[p], p))
            p = prev[p]
        return out
    used = walk(edges)
    second = walk((edges - used) | {(j,i) for i,j in used})
    both = (used - {(j,i) for i,j in second}) | (second & edges)
    path = walk(both)
    return sum(1 << (i//2) for i,j in path if i >= 0 and i % 2 == 0)


def entry(idx, r):
    w,h,_ = r["shape"]

    def pts(items):
        return sum(1 << (x+w*(y+h*z)) for x,y,z in items)

    values = [idx, shape(r['shape']), encode(r['on']), encode(r['off']),
              packing(r), pts(r['cut']), pts(r['bridge']), r['count'], r['changed'],
              r['lags'], r['xy_cost'], r['xz_cost'], str(r['corners']).lower(),
              str(r['corner_robust']).lower(), r['orbit']]
    return '⟨' + ','.join(map(str, values)) + '⟩'


def candidates(data):
    shapes = sorted(set(tuple(r['shape']) for r in data))
    samp = 'def shapes : List Shape := [' + ','.join(map(shape, shapes)) + ']\n\n'
    groups = []
    for i in range(0,len(data),12):
        name = 'run' + str(i+1)
        groups.append(name)
        lines = [entry(j+1,data[j]) for j in range(i, min(i+12,len(data)))]
        samp += f'def {name} : List Entry := [\n  ' + ',\n  '.join(lines) + ']\n\n'
    samp += 'def entries : List Entry :=\n  ' + ' ++ '.join(groups) + '\n'
    write('Entries', ['Atlas.Numbers'], samp)
    proofs = 'set_option maxRecDepth 16384\nset_option maxHeartbeats 0\n\n'
    for i, s in enumerate(shapes):
        proofs += f'theorem graph{i} : graphs {shape(s)} = true := by decide +kernel\n'
    proofs += '\ntheorem checked_shapes : shapes.all graphs = true := by\n  simp only [shapes, List.all_cons, List.all_nil, Bool.and_self, '
    proofs += ', '.join('graph'+str(j) for j in range(len(shapes))) + ']\n\n'
    proofs += 'theorem shape_check : entries.all (fun x => shapes.contains x.s) = true := by decide +kernel\n\n'
    for g in groups:
        proofs += f'theorem ok_{g} : {g}.all Entry.evidence = true := by decide +kernel\n'
    proofs += """
private theorem append_checked {a b : List Entry}
    (u : a.all Entry.evidence = true) (v : b.all Entry.evidence = true) :
    (a ++ b).all Entry.evidence = true := by
  rw [List.all_append,u,v]
  rfl

set_option maxHeartbeats 24000000 in
theorem checked_entries : entries.all Entry.evidence = true :=
  """
    term = "ok_" + groups[0]
    for g in groups[1:]:
        term = f"(append_checked {term} ok_{g})"
    proofs += term + "\n"
    write('Receipts', ['Atlas.Entries'], proofs)

    rotations = 'set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n'
    for i, s in enumerate(shapes):
        rotations += f'theorem sort{i} : check {shape(s)} = true := by decide +kernel\n'
    rotations += '\ntheorem checked_rotations : shapes.all check = true := by\n  simp only [shapes,List.all_cons,List.all_nil,Bool.and_self,\n    '
    rotations += ', '.join('sort'+str(j) for j in range(len(shapes))) + ']\n'
    write('Sorted', ['Atlas.Orient'], rotations)


if __name__ == '__main__':
    OUT.mkdir(parents=True, exist_ok=True)
    records = json.loads((ROOT / 'results' / 'atlas.json').read_text(encoding='utf8'))
    tables(records)
    candidates(records)
