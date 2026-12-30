[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The local nonlinear 4D quantum fold survives integrating every original interior edge
Upgrade to continuum-regge-killing-vacuum-fold.md. For FOUR subdivisions
of the spacelike circle, no longer keep a homogeneous radius/clock
truncation, or just integrate the single coarse lapse. Calculate the
entire Hessian of the original four-dimensional curvature action with
the induced boundary fixed. Both curved classical solutions at 2%
contraction are isolated genuine saddles under ALL available length
variations. At their merger exactly one of eight eigenvalues goes to
zero and the other seven remain positive. This gives an honest local
semiclassical Airy signal from the nonlinear 4D length action.
No whole-integration-domain or spin-foam dominance is presumed.

## Why the eight variables really include the unmeasured bulk
All original vertices lie on the exterior boundary, so there is no
unfixed interior vertex-translation orbit. At each circle layer j
the horizontal AB squared length a_j and staircase opposite-sheet
diagonal AB squared length b_j are the two free links. Every other
raw link is a boundary link (possibly an induced boundary triangulation
diagonal). Order the base vertices A,B before the three equator vertices
and use the usual compatible product staircase. The local full angle
Hessian per layer has variables a_j,a_{j+1},b_j. Its entry (a_j,a_{j+1})
is exactly zero: no simplex contains BOTH horizontal edges (the nodes
A_{j+1} and B_j are incomparable in the staircase), and no single
triangle-area second derivative contains them both.

Write A=K00+K11, P=K02, Q=K12, G=K22. Complete Fourier decomposition
of the real block cyclic Hessian gives the two-by-two Hermitian blocks
 [A, P+Q exp(−iθ); P+Q exp(iθ), G].
Conjugate sine and cosine pairs are retained in the real determinant.
For each common a=−l² and b=a+1/n² the original diagonal row vanishes
identically by the prismatic area proof, not just at a saddle. Thus
P+Q+G=0. At a true stationary root the signed clock mass after b is
relaxed equals s0=F_l/(4n l²), by the chain rule between l and a.
At arbitrary Fourier phase, eliminate the genuine raw b variable only
by its nonzero mass: its partner has Schur mass
 sθ=s0+(2PQ/G)(1−cos θ).
There is no symmetry argument that simply discards θ≠0 or assumes its
Hessian is positive. The coefficients are evaluated directly below.

For every contributing tetrahedral prism divide it into its four
genuine 4-simplices. Each central base tetrahedron has apices
(±l/2,0,0) and equatorial (0,sqrt(l²/4−15/4),±sqrt(3)/2); append
the appropriate ±L_i/(2n) as the fourth coordinate. For each of
the three raw local variations invert the vertex Gram and compute
the variation of each original timelike hinge angle. With face-complement
normal covectors having contravariant components x,y and norms a,b,
overlap c, the signed negative dihedral derivative for metric variation h is
 [x h y−c(x h x/a+y h y/b)/2]/sqrt(ab−c²).
Every triangle with a varied area here is timelike, so the square
root has strictly positive real radicand. Contract with its actual
area derivative and add δ times its area Hessian for the two central
rectangle triangles and the three horizontal AB-C triangles.
All other nonzero deficit areas are fixed boundary data. This computes
the full Schlaefli Hessian; the central finite difference of F is
only an independent numerical check, not the source of P,Q,G.

## Directed results and two-branch interference
At contraction p=.02, n=4, the true l roots are enclosed to 1e−12
near 3.88323016736 and 3.93899874871 by their exact angle equation.
For the shorter branch, directed raw bounds give
 G∈(27.4248,27.4256), s0+2PQ/G∈(13.4496,13.4508).
For the longer branch:
 G∈(9.74359,9.74361), s0+2PQ/G∈(4.90854,4.90856).
At both branches P,Q are negative, sπ≥s_{π/2}>0. By the earlier
proper-clock bounds s0 is negative on the shorter branch and positive
on the longer. There is therefore precisely one negative direction
at the former versus zero at the latter, including every raw degree of
freedom, not just a radial Hessian of a symmetric reduction.

For a compactly supported smooth cutoff selecting neighborhoods of both
stationary geometries, with equal value 1 at each, and Lebesgue measure
in the original eight squared lengths, ordinary stationary phase gives
 Z ~ (2π/Λ)^4 Σ_± exp[iΛ I_±+iπ sig(H_±)/4]/sqrt(|det H_±|).
One may take disjoint small neighborhoods; no stationary point outside
the chosen support is implicitly dropped from an advertised unrestricted
partition function. The relative Maslov phase of upper to lower is
+π/2. The real eight-dimensional determinant equals exactly
 G^4 s0 (s0+2PQ/G)^2 (s0+4PQ/G). The resulting upper/lower amplitude
ratio is 96.66…96.68 with this declared microscopic measure. Their
normalized interference contrast as the relative phase is scanned is
0.0206809…0.0206921 (about 2.07%), not 100% as equal classical saddle
weights would suggest. The previously certified nonzero action split
is what makes the oscillatory phase tunable. A different integration
density changes the ratio by its values at the two saddles; no
measure independence is claimed.

## Real Airy coalescence with all seven transverse edges relaxed
The n=4 critical point is at
 l_c=3.90516200800951…, p_c=0.02460376996143…,
enclosed jointly with radius 1e−11 by a two-dimensional interval
fixed-point inclusion for F=F_l=0. There F_p>59, F_ll>694, and the
same original raw coefficient calculation yields
 G∈(14.7634,14.7638),  s_{π/2}∈(7.38149,7.38212).
Thus exactly seven original transverse directions are positive, with
one simple cubic physical clock. For a nearby arbitrary (l,p), fix
the mean of the horizontal squared lengths to −l². Taking each
horizontal a_j=−l², each diagonal b_j=−l²+1/n², solves the seven other
stationarity conditions exactly: diagonal rows vanish, and the
horizontal rows are equal by circle translation. The transverse Hessian
is nonsingular throughout a small neighborhood. The actual stationary
value after eliminating the transverse fluctuations is therefore the
same physical I(l,p), not an assumed normal form for an arbitrary
scalar lapse.

For a smooth local density nonzero at this geometry, integration of
the seven transverse directions gives a nonvanishing smooth amplitude
times Λ^(−7/2). With p=p_c+uΛ^(−2/3) and bounded u the remaining true
clock integral, after an unobservable common smooth phase is removed,
has leading factor
 Λ^(−1/3) 2π(2/b)^(1/3) Ai(a(2/b)^(1/3)u),
 a=F_p≈59.10851, b=F_ll≈694.24836 .
This follows by rescaling l−l_c=Λ^(−1/3)y in the cubic Taylor form,
or by the standard uniform coalescing-stationary-points analysis of
[Chester, Friedman & Ursell (1957)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/an-extension-of-the-method-of-steepest-descents/A54886638E3801788854B05225F00BF6).
At coalescence the full local eight-link integral thus scales as
Λ^(−23/6), rather than Λ^(−4). This is a finite 48-four-simplex
original Regge path integral (12 per circle interval), conditional
only on the explicitly local smooth support/density. It is not a
postulated minisuperspace integral, an EPRL state sum, or proof all
other topologies/faraway lengths are suppressed.

Receipts: continuum-regge-killing-full-fold-cert.py 65223ec4…:
outward 55-digit intervals on the complete simplex angle/Hessian
contractions, analytic clock derivatives and both roots/critical point.
continuum-regge-killing-full-hessian.py 7f3cb417… gives the independent
double implementation. Core ReggeKillingFullHessian.lean fedef394…
checks the exact branch determinant and Fourier Schur algebra, not
the general stationary phase theorem or interval arithmetic system.
