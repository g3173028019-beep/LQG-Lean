#!/usr/bin/env python3
"""Exact native pointwise cut and full all-color checkerboard parity."""
from itertools import permutations, combinations, product
from collections import Counter

J,K,I,L = 1,2,4,8
X=J|K
END=15
def chain(order):
    v=[0]
    for b in order:
        v.append(v[-1]|b)
    return tuple(v)
def delta(v):
    return bool(v&J)-bool(v&K)
def tri(t):
    return tuple(sorted(t))
def boundary(vert, axis, side):
    return all(bool(v&axis)==bool(side) for v in vert)
def coord(v):
    assert bool(v&J)==bool(v&K)
    return (int(bool(v&J)),int(bool(v&I)),int(bool(v&L)))

seam_inc=Counter()
for p in permutations((J,K,I,L)):
    c=chain(p)
    ds=[delta(v) for v in c]
    assert min(ds)>=0 or max(ds)<=0
    fixed=tuple(v for v in c if delta(v)==0)
    if len(fixed)==4:
        seam_inc[fixed]+=1
assert seam_inc==Counter({chain(p):2 for p in permutations((X,I,L))})
tets=tuple(seam_inc)
tri_inc=Counter(tri(t) for q in tets for t in combinations(q,3))
assert set(tri_inc.values())=={1,2}
squares={}
for ax in (X,I,L):
    for sd in (0,1):
        fs=tuple(t for t in tri_inc if tri_inc[t]==1 and boundary(t,ax,sd))
        assert len(fs)==2
        squares[ax,sd]=set(fs)
assert len(set.union(*squares.values()))==12
assert set.union(*squares.values())=={t for t,c in tri_inc.items() if c==1}

# Exact rank-(1,3) seam signs f(s) f(t). Each selected triangle
# is one true half of a cut boundary square.
selected={
    tri((0,I,I|X)),tri((0,L,L|X)),
    tri((I,I|X,END)),tri((L,L|X,END))
}
assert len(selected)==4
for ax in (I,L):
    other=L if ax==I else I
    assert selected&squares[ax,0]=={tri((0,other,other|X))}
    assert selected&squares[ax,1]=={tri((ax,ax|X,END))}
assert not selected&(squares[X,0]|squares[X,1])

# Translate actual cut facets to compare both neighboring occurrences:
# lower selected singleton and upper selected pair must be distinct
# and exhaust the same physical square.
def globaltri(t,b):
    return tuple(sorted(tuple(a+c for a,c in zip(coord(v),b)) for v in t))
for ax,idx in ((I,1),(L,2)):
    step=tuple(int(q==idx) for q in range(3))
    zero=(0,0,0)
    lo={globaltri(t,step) for t in selected&squares[ax,0]}
    hi={globaltri(t,zero) for t in selected&squares[ax,1]}
    whole={globaltri(t,zero) for t in squares[ax,1]}
    assert lo.isdisjoint(hi) and lo|hi==whole
    assert whole=={globaltri(t,step) for t in squares[ax,0]}

# Off-diagonal contact: start coordinate j-k = -1 (or +1).
# A simplex can only touch at j=1,k=0 (or j=0,k=1),
# so no 3-simplex in its intersection and triangle increments
# use at most I,L. These actual m2 labels remain shared in all-h.
for s in (-1,1):
    for p in permutations((J,K,I,L)):
        c=chain(p)
        fixed=[v for v in c if s+delta(v)==0]
        assert len(fixed)<=3
        assert all((bool(v&J),bool(v&K))==((s==-1),(s==1)) for v in fixed)

def external(t,shape):
    return any(all(v[a]==0 for v in t) or all(v[a]==shape[a] for v in t) for a in range(3))
cases=0
for shape in product(range(1,5),repeat=3):
    f_sign=Counter()
    checker=Counter()
    for b in product(*(range(d) for d in shape)):
        for t in selected:
            f_sign[globaltri(t,b)]+=1
        if (b[1]+b[2])%2==1:
            for tet in tets:
                for t in combinations(tet,3):
                    checker[globaltri(t,b)]+=1
    # Multiplicities on every truly interior cut triangular face:
    # seam selection equals Gauss sum of all tetra in black cut cubes.
    for t in set(f_sign)|set(checker):
        if not external(t,shape):
            assert f_sign[t]%2==checker[t]%2, (shape,t)
    cases+=1
print("exact native plane 6 tetra, external 12 triangles, all fixed phases and off-diagonal contacts: PASS")
print("checkerboard complete triangle parity (all shapes up to 4 each):",cases,"PASS")
