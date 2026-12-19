"""Exact arithmetic regression tests. They do not check proof terms."""
from collections import defaultdict
from fractions import Fraction as R
from itertools import product
from pathlib import Path
import re
from random import Random

def profile(rows):
    law = defaultdict(R)
    for p, x in rows:
        assert p >= 0 and x >= 0
        law[x] += p
    assert sum(law.values()) == 1
    return {x:p for x,p in law.items() if p}

def mix(p, X, Y):
    return [(w * (1 - p), x) for w,x in X] + [(w*p,y) for w,y in Y]

def value(rows):
    return sum((p*x for p,x in rows),R(0))

def penalty(rows):
    v = value(rows)
    return v - sum(p*abs(x-v) for p,x in rows)/3

def fair(x,y):
    return [(R(1,2),x),(R(1,2),y)]

def check_four():
    count = 0
    for j,k in product(range(1,43),range(1,27)):
        a=R(j,k)
        low_high=mix(R(1,2),fair(0,a),fair(a,2*a))
        outer_middle=mix(R(1,2),fair(0,2*a),fair(a,a))
        assert profile(low_high)==profile(outer_middle)
        for b in (R(1,5),R(1,3),R(1,2),R(3,5),R(9,10)):
            def score(x,y):
                return min(x,y)+b*abs(x-y)
            r=score(0,a)
            left=score(r,score(a,2*a))
            right=score(score(0,2*a),a)
            assert left==2*r and right==score(2*r,a)
            assert (left==right)==(b==R(1,2))
            count+=1
    return count

def check_grid():
    count=0
    X=[(R(1,3),R(7,5)),(R(2,3),R(3))]
    Y=[(R(1,7),R(0)),(R(3,7),R(2)),(R(3,7),R(14,3))]
    for n in range(1,65):
        grid=[mix(R(k,n),X,Y) for k in range(n+1)]
        for k in range(1,n):
            assert profile(grid[k])==profile(mix(R(1,2),grid[k-1],grid[k+1]))
            assert 2*value(grid[k])==value(grid[k-1])+value(grid[k+1])
            count+=1
    return count

def check_tables():
    rng=Random(19)
    count=zero=0
    for n in range(2,14):
        for i in range(120):
            weights=[rng.randrange(0,11) for _ in range(n)]
            if n>2 and i%8==0:
                weights[:2]=[0,0]
            if not sum(weights):
                weights[-1]=1
            xs=[(R(w,sum(weights)),R(rng.randrange(16),rng.randrange(1,8))) for w in weights]
            (p,a),(q,b),*tail=xs
            t=q/(p+q) if p+q else R(0)
            zero+=int(p+q==0)
            A=[(p+q,a),*tail]
            B=[(p+q,b),*tail]
            assert profile(xs)==profile(mix(t,A,B))
            assert value(xs)==(1-t)*value(A)+t*value(B)
            count+=1
    assert zero>0
    return count,zero

def check_old():
    X=fair(6,15)
    Y=[(R(1),9)]
    assert penalty(X)==penalty(Y)==9
    assert penalty(mix(R(1,2),X,Y))==R(71,8)
    assert penalty(mix(R(1,2),Y,Y))==9
    assert value(X)==R(21,2)
    assert value(mix(R(1,2),X,Y))==R(39,4)
    d=R(21,2)
    A=penalty(fair(penalty(fair(6,d)),penalty(fair(d,15))))
    B=penalty(fair(penalty(fair(6,15)),penalty(fair(d,d))))
    assert A==9 and B==R(19,2)
    assert penalty([(R(1,4),x) for x in (6,d,d,15)])==R(39,4)

def check_sources():
    base=Path(__file__).resolve().parents[1]/'V3'
    modules=list(base.glob('T19Four*.lean'))
    assert len(modules)==4
    for p in modules:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',p.read_text(encoding="utf-8"))
    core=(base/'T19FourScore.lean').read_text(encoding="utf-8")
    assert re.findall(r'^import (.*)$',core,re.M)==['Std']
    assert 'weighted' not in core[:core.index('abbrev Entries')]
    link=(base/'T19FourChoice.lean').read_text(encoding="utf-8").split('theorem t19_window_four')[0]
    for forbidden in ['Indicator.standard','Indicator.unique','prior_unique','WindowProof.Reads',
                      'Self.Step','Subdivision.Check','T19Closure.lmc','Value.scan']:
        assert forbidden not in link
    print('Source scan: 4 files, no proof placeholders. Independent core imports Std only.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O to enable assertions")
    print('Four-cell checks across trial binary scores:',check_four())
    print('Rational grid checks:',check_grid())
    count,zero=check_tables()
    print('Finite table identities:',count,'including two zero leading masses:',zero)
    check_old()
    print('Old score: tied 9,9; after equal mixing with 9: 71/8,9.')
    check_sources()
    print('Arithmetic regression and source scan passed. No Lean kernel verification in this script.')
