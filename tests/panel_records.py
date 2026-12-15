"""Independent complex phasor check for the finite panel and its archived counters."""
import cmath
import json
import math
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src"))
from masks import EXAMPLES, require
import panel


def direct(k, row, site=None):
    x, y = k
    step = cmath.exp(1j * math.tau * x), cmath.exp(1j * math.tau * y)
    def point(i, j):
        return step[0]**i * step[1]**j
    motif = sum(point(j % 6, j // 6) for j in range(54) if row[j] == '#')
    array = sum(point(12*i, 12*j) for i in range(3) for j in range(3))
    current = motif*array
    if site is not None:
        cell, repeat = divmod(site, 9)
        px, py = repeat % 3 * 12 + cell % 6, repeat // 3 * 12 + cell // 6
        current += (-1 if row[cell] == '#' else 1) * point(px, py)
    return abs(current/9)**2


def check():
    data = json.loads((ROOT/"results/coupon/panel.json").read_text(encoding="utf-8"))
    _, a, b = EXAMPLES['plane']
    table, reference = panel.table()
    require(data['tilt'] == reference and data['clean'] == table[0], 'exact panel receipt')
    t = 25*math.acos(1/16)/(2*math.pi) - 6
    points = [(t, 71*t), (1/12, 0), (0, 1/12), (1/12, 1/12), (1/12, -1/12),
              (1/10, 0), (0, 1/10)]
    require(abs(t)*72 < 1/8 and len(data['frequencies']) == 7, 'tilt')
    for j, q in enumerate(points):
        require(math.dist(q, data['frequencies'][j]) < 1e-12, 'direction')
        require(abs(direct(q, a)-direct(q, b)) < 1e-9, 'clean pair')
        for i, row in enumerate(table):
            if i == 0:
                power = direct(q, a)
            else:
                base, site = divmod(i-1, 486)
                power = direct(q, (a, b)[base], site)
            require(abs(row[j]-power) < 1e-9, 'phasor comparison')
    require(len({tuple(r[1:5]) for r in table}) == 109 and len({r[0] for r in table}) == 973,
            'identifiability')
    for i in range(1, len(table), 9):
        require(all(t[1:5] == table[i][1:5] for t in table[i:i+9]), 'repeated order')
    def distance(p, q):
        return max(abs(p[j]-q[j]) for j in range(1, 7))
    gap = min(distance(p, q) for p, q in combinations(table, 2))
    require(abs(gap-(math.sqrt(3)-1)/9) < 1e-12, 'six-reading gap')
    require(abs(gap-distance(table[1 + 14*9 + 1], table[1 + 15*9 + 1])) < 1e-12, 'gap witness')
    require(data['seed'] == 20261214 and data['trials'] == 2048, 'experiment settings')
    specs = [(a, n) for a in ['one', 'four', 'six'] for n in [None, 10**6, 10**7, 10**8]]
    require([(r['model'], r['expected_clean_count']) for r in data['rows']] == specs, 'conditions')
    for r in data['rows']:
        trials = 2048 if r['expected_clean_count'] else 1
        require(0 <= r['false_alarms'] <= r['clean'] == 2*trials and r['edits'] == 972*trials,
                'trial counts')
        require(0 <= r['joint_correct'] <= r['local_correct'] <= r['edits'] - r['missed_edits']
                <= r['edits'], 'nested counts')
        require(1 <= r['weakest_label'] <= 972 and 0 <= r['weakest_correct'] <= trials
                and r['weakest_correct']*972 <= r['joint_correct'] <= r['weakest_correct']+971*trials,
                'weakest case')
        if r['model'] == 'four':
            require(r['joint_correct'] <= 108*trials, 'constant copy tie rule')
        if not r['expected_clean_count']:
            require(r['joint_correct'] == (108 if r['model'] == 'four' else 972)
                    and r['local_correct'] == 972 and not r['false_alarms'], 'exact outcomes')
    print("Checked 973 labels at seven directions, 472,878 six-channel pairs and 12 panel conditions.")


if __name__ == "__main__":
    check()
