"""Recompute the performance tables from per-round workload times."""

import csv
from collections import defaultdict
from pathlib import Path
from statistics import median

groups = defaultdict(list)
with Path(__file__).with_name("rounds.csv").open(encoding="utf-8") as f:
    for row in csv.DictReader(f):
        key = tuple(
            row[k] for k in ("platform", "compiler", "workload", "run", "evaluations")
        )
        groups[key].append(
            (int(row["round"]), float(row["upstream_us"]), float(row["candidate_us"]))
        )

print("Median microseconds per workload. Speedup = upstream / candidate.")
print(
    "Platform    Compiler      Workload    Run   Count   Upstream   Candidate   Speedup   Wins"
)
for (platform, compiler, name, run, count), rows in sorted(groups.items()):
    index, baseline, patch = zip(*rows)
    rounds = 25 if name == "Shuffled" and platform == "Linux Arm" else 31
    if sorted(index) != list(range(1, rounds + 1)):
        raise ValueError("Missing or duplicate measurement")
    u, v = median(baseline), median(patch)
    wins = sum(a > b for a, b in zip(baseline, patch))
    print(
        f"{platform:<11} {compiler:<13} {name:<11} {run:>3} {count:>7} {u:>10.3f} {v:>11.3f} {u / v:>8.3f}× {wins:>4}/{rounds}"
    )

print("Endpoint correction on Arm, extra microseconds per 4,096 CDF calls")
joins = defaultdict(list)
with Path(__file__).with_name("junction.csv").open(encoding="utf-8") as f:
    for row in csv.DictReader(f):
        joins[row["compiler"]].append(
            (float(row["previous_us"]), float(row["candidate_us"]))
        )
for cc, times in sorted(joins.items()):
    before, after = zip(*times)
    print(cc, f"{median(after) - median(before):.2f}")
