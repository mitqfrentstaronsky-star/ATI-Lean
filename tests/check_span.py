"""Finite independent arithmetic & graph checks. Standard Python only. No Lean compilation."""
from itertools import product, combinations, permutations
from fractions import Fraction as F


def subsets(xs):
    xs = tuple(xs)
    for n in range(len(xs)+1):
        yield from combinations(xs, n)


def spans():
    T = range(5)
    intervals = [(a, b) for a in T for b in T if a <= b]
    checks = latest = trims = same = diff_date = 0
    for roots in product(intervals, repeat=3):
        born, end = roots[0]
        # Positions without any event are permitted except at a root endpoint.
        anchors = {b for _, b in roots}
        for other in subsets(set(T)-anchors):
            events = anchors | set(other)
            union = {t for t in events if any(a <= t <= b for a, b in roots)}
            filtered = {t for t in union if born <= t}
            islast = all(b <= end for _, b in roots)
            assert islast == all((end <= y) == all(b <= y for _, b in roots) for y in T)
            if islast:
                latest += 1
                assert filtered == {t for t in events if born <= t <= end}
                for k in T:
                    ext = {t for t in events if born <= t <= k}
                    same_flag = (filtered == ext)
                    assert same_flag == (end <= k and not any(end < t <= k for t in events))
                    assert (all((end <= y) == (k <= y) for y in T)) == (end == k)
                    same += same_flag
                    diff_date += same_flag and end != k
            for y in T:
                debt = lambda xs: sum(2*t+1 for t in xs if t > y)
                assert (debt(filtered) == 0) == (debt(union) == 0)
                if y >= born:
                    assert debt(filtered) == debt(union)
            checks += 1
            trims += bool(union-filtered)
    print('historical supports:', checks, 'latest:', latest, 'nontrivial trims:', trims)


    print('equal event sets:', same, 'including unequal dates:', diff_date)


def horizons():
    checks = 0
    for base, now, a, b, c in product(range(6), repeat=5):
        fronts = [a, b, max(c, now)]
        hi = max(base, *fronts)
        hits = [k for k in range(8) if base <= k and all(j <= k for j in fronts)
                and (k <= base or any(k <= j for j in fronts))]
        assert hits == [hi]
        if base <= now < hi:
            assert any(now < j for j in fronts)
        checks += 1
    print('endpoint checks:', checks, 'with coverage and source')
    assert max(400, 0) == 400 and not 400 < 400
    assert max(600, 400) == 600 > 400


def projections():
    checks = 0
    for xs in product((0,1,3), repeat=6):
        for p in (F(0), F(1,3), F(1,2), F(1)):
            mu = [p*xs[i]+(1-p)*xs[i+3] for i in range(3)]
            levels = [F(4,3)]
            for q in mu:
                levels.append(levels[-1]+q)
            for mids in subsets([1,2]):
                edges = (0,)+mids+(3,)
                v = sum(levels[j]-levels[i] for i,j in zip(edges,edges[1:]))
                assert levels[0] + v == levels[-1]
                checks += 1
    print('metered partitions:', checks)
    laws=[]
    for u,v,a,b,p in product(range(3),range(3),range(2),range(2),[F(0),F(1,2),F(1)]):
        raw=p*u+(1-p)*v
        prior=p*a*u+(1-p)*b*v
        safe=(not p or a or not u) and (p==1 or b or not v)
        assert 0 <= prior <= raw and bool(safe)==(prior==raw)
        laws.append((raw,prior,safe))
    cases=0
    for (q,z,s),(q2,z2,_) in product(laws,repeat=2):
        if s and q2 <= q:
            assert z2 <= z
            cases += 1
    print('selected-item sufficient condition:', cases)
    assert 9 < 10 and 9 > F(10,2)


def graphs():
    n=4
    nodes=range(n)
    pairs=tuple(combinations(nodes,2))
    logs=list(subsets(pairs))
    def connected(live,log):
        reached={min(live)}
        for _ in nodes:
            for a,b in log:
                if a in live and b in live and (a in reached or b in reached):
                    reached.update((a,b))
        return reached==live
    tested=bad=weaker=good=off=0
    for q in product(range(3),repeat=n):
        larger={(a,b) for a,b in product(nodes,repeat=2) if q[a]>q[b]}
        for final in subsets(larger):
            live=set(nodes)-{b for a,b in final}
            tops=all(q[b]==max(q) for b in live)
            for log in logs:
                # Generated numerical objections in the completed log.
                initial={(a,b) for a,b in larger if (min(a,b),max(a,b)) in log}
                lost={(a,b) for (a,b) in initial if b in live}
                # In this finite ordered test no genuine strict objection can be refuted.
                revision=not lost
                effective=all((a,b) in final for a,b in initial)
                if not connected(live,log):
                    off += revision and not tops
                    continue
                tested += 1
                assert revision==tops
                if tops:
                    good += 1
                    weaker += not effective
                else:
                    bad += 1
                    assert any(q[a]>q[b] and b in live for a,b in lost)
    assert bad and good and weaker and off
    print('connected graphs:',tested,'all survivors top:',good,'lost objection:',bad)
    print('good without pairwise retention:',weaker,'disconnected counterexamples:',off)


def scan():
    # Fold from the tail as in Recognition.scan. Test all orderings and
    # tied ranks, common past values and nonzero common tail shifts.
    cnt=0
    for q in product(range(3),repeat=4):
        for order in permutations(range(4)):
            for offset in (-3,0,5):
                w=order[0]
                for m in reversed(order[1:]):
                    if q[w]+offset < q[m]+offset:
                        w=m
                assert q[w]==max(q)
                cnt += 1
    print('sequential comparisons:',cnt)


def veto():
    left,right=F(6+15,2),F(9)
    def issue(a,b,lprob,rprob):
        if b < a:
            if rprob <= lprob:
                return 'left'
        return 'right'
    assert left>right
    assert issue(left,right,F(1,2),1)=='right'
    assert issue(left,right,1,1)=='left'
    assert issue(9,9,1,1)=='right'
    print('common [0,1], mean + threshold guard:',left,'vs',right,'issued right')


if __name__=='__main__':
    assert __debug__, 'Do not disable assertions'
    spans()
    horizons()
    projections()
    graphs()
    scan()
    veto()
    print('PASS (finite samples only, not a Lean verification)')
