"""Rational examples and source checks for the additive T19 draft. Not a Lean checker."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]


def check_sources():
    def read(name):
        return (root / name).read_text(encoding="utf-8")
    src = read("T19OpenHistory.lean")
    new_type = src.split("structure OpenRoot ", 1)[1].split("/-- 忘掉", 1)[0]
    prev_type = read("ATI/Reconstruction/RootReadout.lean").split(
        "structure RootReadout ", 1)[1].split("variable (R :", 1)[0]
    assert new_type.strip() == re.sub(r"^  (finish|completed) : .*\n", "",
                                     prev_type, flags=re.M).strip()
    assert "RootReadout" not in src.split("variable (R : OpenRoot", 1)[1]
    for forbidden in ("R.finish", "R.completed", "rootChain", "RootAuthority.segment",
                      "Identity.full", "factual_finish"):
        assert forbidden not in src
    local = read("T19Prefix.lean")
    for forbidden in ("RootReadout", "OpenRoot", "PreviewRound", "Chain", "resolved", "finish"):
        assert forbidden not in local
    def signature(name, thm):
        text = read(name).split("theorem " + thm + " ", 1)[1].split(" := by", 1)[0]
        return re.sub(r"\s+", " ", text.replace("SourceClosure.", ""))
    assert signature("FoldReduction.lean", "t19_final_fold") == signature(
        "T19Compatibility.lean", "t19_final_fold_via_open")
    for filename in ("T19Prefix", "T19OpenHistory", "T19Compatibility",
                     "T19FiniteFrontier", "T19FiniteAssembly", "T19Dependencies"):
        text = read(filename + ".lean")
        assert not re.search(r"\b(sorry|admit|axiom|sorryAx|unsafe)\b", text), filename
    print("Source checks passed. The legacy theorem has the same statement.")


def gaps():
    # Four nested cuts. For each arbitrary common reference offset,
    # the two tested readings need not be correct in absolute terms.
    vals = [F(0), F(1, 3), F(7, 6), F(11, 3)]
    count = 0
    for o, a, b, y, ref, scale, intercept in product(
            vals, vals, vals, vals, [F(-2), *vals, F(10, 7)],
            [F(1, 7), F(1), F(5, 3)], [F(-1), F(0), F(1, 5)]):
        u, v = a-o, b-o
        z, w = ref-o-y+a, ref-o-y+b
        assert o+z+(y-a) == o+w+(y-b) == ref
        assert z-w == a-b
        assert (scale*z+intercept > scale*w+intercept) == (a > b)
        shifted = scale*(w-v)+intercept
        assert (scale*z+intercept, scale*w+intercept) == (scale*u+shifted, scale*v+shifted)
        for cut in vals:
            rem = vals[-1]-cut
            assert (o+u+cut-a == cut+rem) == (rem == 0)
        count += 1
    print("Exact gap, calibration and certificate translations:", count)


def frontier():
    # Every action has two rows, delayed events with exact rational masses.
    count = 0
    def level(act, k):
        return F(1, 3)*int(k >= act[0]) + F(2, 3)*int(k >= act[1])
    acts = list(product(range(1, 5), repeat=2))
    for a, b in product(acts, repeat=2):
        end = max(*a, *b)
        gaps = [level(a,k)-level(b,k) for k in range(end+4)]
        changes = [k+1 for k in range(len(gaps)-1) if gaps[k+1] != gaps[k]]
        for start in range(4):
            first = max([start] + changes)
            assert first <= max(start, end)
            assert len(set(gaps[first:])) == 1
            assert all(len(set(gaps[k:])) > 1 for k in range(start, first))
            if first > start:
                assert gaps[first] != gaps[first-1]
            count += 1
    print("Finite-menu cases with least frontier:", count)
    for b in range(10000):
        m, n, k = b+1, 0, b+1
        def diff(t):
            return int(m+1 <= t)-int(n+1 <= t)
        assert k >= b and diff(k) != diff(k+1)
    print("Infinite-menu example checked at b = 0 through 9999.")


if __name__ == "__main__":
    check_sources()
    gaps()
    frontier()
    print("These checks are not a Lean compilation or kernel verification.")
