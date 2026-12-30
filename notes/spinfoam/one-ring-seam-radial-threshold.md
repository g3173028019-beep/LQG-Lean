[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact onset of the shared radial-spin sum for the metric-repaired cap

We return to the **original unmeasured 24-cell Lorentzian EPRL transfer**, with the matched bivalent incoming cap, the 32/36-colour outgoing family of one-ring-macro-metric.md and the same fixed curved equator h. This solves its complete compact side-admissibility problem at the level of the least required shared radial spin. The result is an exact zero statement on all lower histories in the full unmeasured coefficient. The upper witness establishes nonempty *kinematical support*, not a lower on the integrated amplitude.

## 1. True graph, two seam radii, no arbitrary angular cutoff

Label the four extra nonmatched integer output face colours at the middle vertices i=5,9 by
- X5 on (5,7), X9 on (9,11), towards the seam component containing 3;
- Y5 on (4,5), Y9 on (8,9), towards the seam component containing 12.

In R the inactive slice edges (both input and output colour zero) are exactly (3,7),(3,11),(4,12),(8,12). Their side Gauss constraints therefore force r3=r7=r11=p and r12=r4=r8=q, with no assumption that p=q. The remaining four interior radii are e=r1, f=r13 and t5,t9. At the original two once-active extreme/seam edges the genuine compact triangles are (p,B,e),(q,C,f). At each middle vertex i the **four** triangles are
    (p,X_i,t_i), (q,Y_i,t_i), (e,B,t_i), (f,C,t_i).
These follow from the true side tetra (incoming zero face, specified outgoing face, the two endpoint radials), not from a model angular transition. On every matched edge of area colour a_e the exact four-leg invariant condition is that (a_e,a_e,r_v,r_w) admits a singlet. The elementary matching range condition is |r_v-r_w|≤2a_e and r_v+r_w integral; a genuine matching intermediate spin |r_v-r_w| then suffices (the other inequalities are automatic). Input and output cap invariants are assumed separately nonempty; the geometric one-ring satisfies that. No reordering of noncompact integrals or picking a term in a signed expansion is required.

Define, in physical spin units,
    m_i=min(X_i,Y_i,2B,2C),
    D_i=max(X_i,Y_i)-m_i,   R*=max(D5,D9)/2 .
**The minimum of max(p,q) over all compact-admissible radial/side-tag data equals R*.** The ordinary spin labels X,Y,B,C are integers, while p and q are half-integers, so this is literal equality without rounding error. It applies whenever B,C≥0, max(B,C)≤2 min_e a_e, as holds in the original growing boxes. The inactive edge and matched-edge conditions for the whole actual half are included.

Necessity: put R=max(p,q). At each i, max(X_i,Y_i)≤R+t_i. Both new-colour triangles bound t_i≤R+min(X_i,Y_i). The true old triangles also imply t_i≤B+e≤2B+p and t_i≤C+f≤2C+q. Together these give max(X_i,Y_i)≤2R+m_i. This argument still holds if cap shapes are superposed or entangled and uses no sign choice.

Attainment: for any half-integer R≥R* take
    p=q=R,  e=R+B, f=R+C, t_i=R+m_i.
All triangle inequalities and all parity conditions hold together: for the X,Y sides, |t_i-R|=m_i≤X_i,Y_i≤2R+m_i; for the true B,C sides, m_i∈[0,2B]∩[0,2C]. On the seven matched edges the endpoint differences are 0,B,C or |B-C|, hence ≤2a_e. The matched side tags all exist (their bases may have large rank). The reflected other half admits the same construction for a mirrored completion or the k-transported arrangement of these colours, at the same shared p=q; a common compatible cut-side tag can be picked since its actual space is identical. Nothing in this witness fixes a *nonzero* local vertex or removes the coherent sum over all internal recouplings at that cut datum.

## 2. Exact zero of the whole low-radial part on a macroscopic family of actual matched shapes

Recall the previous six-tetra-per-half Euclidean construction. Four neighbouring new vertices are chosen at height h in [η√J,2η√J], with the signed affine-distance solution. For a fixed positive (sufficiently small) η the exact repaired area ε satisfies
    ε²=(lh/2)²+(b+s1−s0)²,  s_i=√(a²−l_i²h²/4);
    s1−s0=(l0²−l1²)h²/[4(s0+s1)].
The old b is B for the X-neighbors and C for the Y-neighbors, or their area eigenvalues if that convention is used. All fixed triangle side lengths are in [c√J,C'√J], and a/J,b/J bounded above and away from zero. Thus s1−s0=O(η²J), uniformly; 0≤ε−b≤C_0 η²J by dividing the difference of squares by ε+b≥2b. Choose η sufficiently small so this error is <J/1000; this leaves an actual interval containing c_η J true integer spins for each new face. These are still nondegenerate tetrahedra with lower three-volume c_η J^(3/2), and the six physical tetra in each half share exactly matched labeled edge lengths. The exact-eigenvalue convention only alters the spin lower/upper by O(1); it does not alter the leading inequalities.

Since C-B≥J/192, for large J all these repaired colour tuples have Y_i-X_i≥J/250 uniformly. (1/192−1/1000>1/250). By the exact threshold, at least one of the six true seam radial spins must therefore be ≥J/500. There are order J^4 new-colour choices at each fixed B,C. In the actual full unmeasured matrix element, the entire region max(p,q)<R* contributes **exactly zero**, for any outgoing invariant tags whatsoever, not just the chosen LS ray, at any ordinary finite Immirzi parameter. In particular all histories with bounded or sublinear shared spins vanish identically on this robust macroscopic family. The exact formula also detects the independent floor (max(X_i,Y_i)-2min(B,C))/2, even for nearly equal new colours too large to slip past the old extreme stars.

This is stronger than saying “the old positive proof no longer applies”: the previous r=0 forced theta channel and its entire enlarged o(J) neighbourhood are physically absent. The obstruction is to propagation by *low shared radial spin*, not to the whole transition or to global Regge existence. The high-radial histories which the original path sum actually needs are *present in the side support* already at R*, but proving their integrated noncancellation or quantitative weight remains unresolved. The result is a necessity for every unmeasured contribution on these actual boundary colours; it is not a projection in the middle regarded as the original amplitude.

## 3. Near-onset compact shape constraint

For example when Y_i≥X_i and m_i=X_i controls the maximum, the nonnegative triangle defects d1=p+X_i-t_i and d2=t_i+q-Y_i satisfy
    d1+d2=p+q-(Y_i-X_i)≤2(max(p,q)-R*).
At the minimizing radius both facets must saturate and p=q=R*. If max(p,q)=R*+o(J), all three spins here are of order J on the above separated boxes and both defects are o(J). In the exact three-spin invariant, the Casimir scalar product for a coupling j1,j2→j3 is [(j3(j3+1)-j1(j1+1)-j2(j2+1))]/2. At j3=j1+j2-o(J), its normalization by √(j1(j1+1)j2(j2+1)) tends to +1. Hence both relevant pair-coupling shapes approach the actual aligned extremal symbols (legs interpreted with their usual outward duals). This describes the genuine side Gauss data, not an outgoing all-tetra volume statement. When the controlling old ceiling is instead 2B, one analogously sums the three nonnegative defects p+B-e, e+B-t_i, t_i+q-Y_i. These are the actual adjacent sectors that must be analysed for a possible high-radial signal.

## Verification and scope

OneRingSeamRadialThreshold.lean is standard-core Lean: necessary lower, parity-exact simultaneous trivalent lift, all four classes of matched sides, macroscopic difference and both sharp near-facet estimates. The original graph replay verifies the real routing, seven matched edges, both components and all 21 Gauss sides simultaneously, including reconstructed matched intertwiners. No full build or truncated integral was run. The geometric O(η²J) and noncompact transfer interpretation are given analytically above. No conclusion about the magnitude of the full 32/36 transition or the source-free pressure end follows from Gauss support alone.
