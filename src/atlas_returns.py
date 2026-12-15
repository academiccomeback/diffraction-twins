"""Render positive post-edit pairs in the atlas using zero-based bit positions.

The generated constants are data for Lean. Membership, agreement, cardinality,
and the completeness questions are handled by other modules.
"""
import json
from atlas_certificate import ROOT, OUT, encode, natlist, write
from return_audit import unpack


def records():
    base = ROOT / "results"
    atlas = json.loads((base / "atlas.json").read_text(encoding="utf8"))
    raw = json.loads((base / "changes.json").read_text(encoding="utf8"))
    by_id = {q["case"]: [(r["toggles_A"], r["toggles_B"]) for r in q["collisions"]]
             for q in raw["atlas_radius3"]}
    for line in (base / "radius.txt").read_text(encoding="ascii").splitlines():
        tag, i, u, v, *_ = line.split()
        if tag == "return":
            k = int(i)
            n = len(atlas[k-1]["on"])
            by_id[k].append((unpack(u, n), unpack(v, n)))
    for i, x in enumerate(atlas,1):
        a,b = encode(x['on']),encode(x['off'])
        changed = sorted((a ^ sum(1 << k for k in u), b ^ sum(1 << k for k in v))
                         for u,v in by_id[i])
        assert changed and len(set(changed)) == len(changed)
        radius = max(max(len(u),len(v)) for u,v in by_id[i])
        yield i,x,a,b,radius,changed


def book(data):
    body = '/-! Post-edit masks at the first positive return in each row.\n'
    body += 'The two components use the same position encoding as Atlas.Data. -/\n\n'
    clauses = []
    radii = []
    for i,_,_,_,r,targets in data:
        names = []
        for n in range(0,len(targets),72):
            name = f'hit{i}p{n}'
            names.append(name)
            body += f'def {name} : List Pair :=\n  {natlist(targets[n:n+72])}\n\n'
        body += f'def hit{i} := ' + ' ++ '.join(names) + '\n'
        clauses.append(f'hit{i}')
        radii.append(str(r))

    def chunked(name, kind, seq, n=24):
        groups = []
        for i in range(0,len(seq),n):
            groups.append('[' + ', '.join(seq[i:i+n]) + ']')
        return f'\ndef {name} : List {kind} :=\n  ' + ' ++\n  '.join(groups) + '\n'

    body += chunked('answers','(List Pair)',clauses)
    body += chunked('radii','ℕ',radii)
    body += '\n/-- The argument is a one-based atlas ID. -/\n'
    body += 'def hits (j : ℕ) := answers[j-1]?.getD []\n'
    body += 'def radius (j : ℕ) := radii[j-1]?.getD 0\n'
    write('Book', ['Atlas.Orient'],body)



def receipts():
    rows = json.loads((ROOT / "results/first_returns.json").read_text(encoding="utf8"))
    assert [row["case"] for row in rows] == list(range(1, 263))
    text = '/-! Per-row certificates for the upper bounds, distinctness and\n'
    text += 'post-edit crossing and contact counts on page 25. -/\n\n'
    text += "def survivors : List ℕ :=\n  "
    counts = [str(t["both"]) for t in rows]
    text += " ++\n  ".join("[" + ", ".join(counts[i:i+24]) + "]" for i in range(0,262,24))
    text += "\n\ndef retained (j : ℕ) := survivors[j-1]?.getD 0\n"
    text += """
def accepted (x : Entry) (p : Pair) := keeps x.s p.1 p.2

def firstTest (x : Entry) (p : Pair) :=
  p.1 ≤ board x.s && p.2 ≤ board x.s && samePower x.s p.1 p.2 &&
    mass x.s.volume (x.a ^^^ p.1) == radius x.id &&
    mass x.s.volume (x.b ^^^ p.2) == radius x.id

def claims (x : Entry) :=
  let l := hits x.id
  let k := radius x.id
  (x.s.volume < 128) && (k == 3 || k == 4 || k == 6) &&
  !l.isEmpty && inOrder l && l.all (firstTest x) &&
  (l.filter (accepted x)).length == retained x.id &&
  ((retained x.id == 0) == (x.id == 82 || x.id == 146))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
    ids = list(range(1,263,12))
    for i in ids:
        text += f'theorem receipt{i} : run{i}.all claims = true := by decide +kernel\n'
    text += """
private theorem combine {l r : List Entry} (a : l.all claims = true)
    (b : r.all claims = true) : (l ++ r).all claims = true := by
  rw [List.all_append,a,b]; rfl

set_option maxHeartbeats 24000000 in
theorem checked_returns : entries.all claims = true :=
"""
    proof = 'receipt1'
    for i in ids[1:]:
        proof = f'(combine {proof} receipt{i})'
    text += '  ' + proof + '\n'
    write('HitReceipts', ['Atlas.Book'], text)


if __name__ == '__main__':
    OUT.mkdir(exist_ok=True)
    book(list(records()))
    receipts()
