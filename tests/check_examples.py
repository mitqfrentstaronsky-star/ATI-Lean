"""独立的有限算例检验。仅 Python 标准库。不是 Lean 编译记录。"""
from fractions import Fraction as F
from itertools import product, combinations

def frontier(rows):
    return max([0] + [end for end, q in rows if q is not None and len(set(q)) > 1])

def total(rows, h, m):
    return sum((xs[m] for end, xs in rows if end <= h and xs is not None), F(0))

def compare(rows, h, a, b):
    # 同时减去任意一个共同数，保留差额。
    x = y = F(17, 5)
    for end, q in reversed(rows):
        u = v = F(0)
        if q is not None and end <= h:
            u, v = q[a], q[b]
        k = (x + u)/3
        x, y = x+u-k, y+v-k
    return x-y

def check_windows():
    data = [None] + list(product((F(0),F(1,2),F(3)),repeat=2))
    tested = omitted = cancel = 0
    for seq in product(data,repeat=3):
        rows = list(zip([1,3,5],seq))
        b = frontier(rows)
        B = max(b, 4)
        tau = max(B, 8)
        d = lambda h: total(rows,h,0)-total(rows,h,1)
        assert d(b)==d(B)==d(tau)
        if d(tau)==0 and b>0:
            cancel += 1
        for h in range(0,7):
            missed = [t for t,q in rows if t>h and q is not None and q[0]!=q[1]]
            assert (h<b)==bool(missed)
            balance = compare(rows,h,0,1)
            assert balance == d(h)
            if h>=b:
                assert balance==d(tau)
            if balance==0 and d(tau)!=0:
                assert missed
                omitted+=1
            tested+=1
    print(f'windows: {tested}, omitted witnesses: {omitted}, cancellations: {cancel}')

def check_graphs():
    # 枚举四个候选的所有三值报告、有据的任意严格关系及留存项间的比较边。
    A = range(4)
    valid = failed_without_binding = disconnected = 0
    for q in product(range(3),repeat=4):
        allowed = [(i,j) for i in A for j in A if q[i]>q[j]]
        for keep in product((False,True), repeat=len(allowed)):
            D = {p for p,k in zip(allowed,keep) if k}
            live = {j for j in A if not any((i,j) in D for i in A)}
            assert live
            pairs = list(combinations(sorted(live),2))
            for recorded in product((False,True),repeat=len(pairs)):
                edges = {p for p,k in zip(pairs,recorded) if k}
                seen = {min(live)}
                for _ in A:
                    for i,j in edges:
                        if i in seen or j in seen:
                            seen.update((i,j))
                effective = all(q[i]==q[j] or (i,j) in D or (j,i) in D for i,j in edges)
                top = all(q[a]==max(q) for a in live)
                if seen==live and effective:
                    valid+=1
                    assert top
                if seen==live and not effective and not top:
                    failed_without_binding+=1
                if seen!=live and effective and not top:
                    disconnected+=1
    assert failed_without_binding and disconnected
    print(f'graphs passing hypotheses: {valid}, failures without binding: {failed_without_binding}, failures without connectivity: {disconnected}')

def examples():
    rows = [(1,(1,1,F(1,2))), (400,(4,4,6)),(500,None),(600,(5,5,5))]
    assert frontier(rows)==400
    assert frontier([(e, None if q is None else q[:2]) for e,q in rows])==0
    assert compare(rows,1,2,0)==F(-1,2)
    assert compare(rows,400,2,0)==compare(rows,600,2,0)==F(3,2)
    assert total(rows,600,0)==total(rows,400,0)+5
    assert frontier([(1,(9,6)),(2,(6,9))])==2
    assert compare([(1,(9,6)),(2,(6,9))],2,0,1)==0
    assert min(9,6)==min(6,6) and compare([(1,(9,6))],1,0,1)==3
    print('400-year comparison: -1/2 -> +3/2. Common tail adds 5. 9/6 clipping erases 3.')

if __name__=='__main__':
    examples()
    check_windows()
    check_graphs()
    print('Python checks passed. No Lean kernel check performed.')
