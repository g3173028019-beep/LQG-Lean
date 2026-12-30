[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What if the gravitational path measure is induced from the actual spacetime metrics?
Flat coordinate measure and unit-symbol canonical spatial composition gave
opposite fine-circle predictions for interference of the two curved Regge
vacua at identical boundary. Here is an independent, intrinsic third test.
Pull the usual covariant ultralocal trace forms on metric variations back
from the individual actual four-simplices to all 2n free raw squared lengths;
use the absolute volume density of that induced form. This fixes the answer
without assigning a coefficient to either branch. At four layers the
volume-Hessian choice raises contrast from about 2.07% to about 76%. Under
refinement it STILL tends to zero, but with exponential base 1.08931155
rather than the raw 2.8141235. At a spatially coalescing pair the distinct
measures instead have explicit distinct finite visibility profiles.
This is not an assumption about which measure EPRL selects.

## Specify the gravitational integration density before comparing the two saddles
The background is the previously certified two genuine homogeneous 4D
Dirichlet fillings of the timelike bipyramid times a spacelike circle. All
its vertices lie on the boundary; all 2n remaining variables vary freely.
In barycentric edge coordinates of each four-simplex let g be its actual
Lorentzian flat Gram and H_i=partial g/partial q_i for one of the genuine
free squared lengths. Extend H_i by zero off its incident simplices. Define
 D_ij(c)=sum_sigma |V_4(sigma)| {
  tr(g^-1 H_i g^-1 H_j)+c tr(g^-1 H_i)tr(g^-1 H_j) }.
Use sqrt(|det D(c)|) times the product of the original dq_i. This density
is covariant under relabeling the free coordinates; its metric on shape
space need not be positive definite. We have fixed the volume weight,
not varied every possible simplicial measure. Compare the intrinsic
length-supermetric construction for *three-dimensional spatial* geometries
in [Hartle, Miller and Williams](https://arxiv.org/abs/gr-qc/9609028);
we explicitly pull back a *four-dimensional Lorentzian* form here. See
[Hamber and Williams](https://arxiv.org/abs/hep-th/9708019) for the distinct
issue of selecting a measure by comparison with the weak-field continuum.
At c=-1 the summand is precisely -|V_4|^-1 partial_i partial_j |V_4|²,
since each g is affine in the raw squares and differentiating det g twice
gives trace product minus trace of product. Thus this case can be defined
from squared simplex volumes alone. c=-1/2 is the other familiar
trace-reversed contraction; the two are not identified.

## Direct contraction of all original metric variations
Use the base tetrahedron coordinates
 A,B=(±l/2,0,0), C,C'=(0,h,±e/2), e=sqrt(3),
 h²=(l²-15)/4, R=l²/4-3=h²+e²/4.
For a uniform segment let U=1-p, the apex/ring fibre lengths be 1,U in
units of d=1/n. For each of four staircase simplices per base tetrahedron,
the inverse Gram is Q+w w^T/d², where T is the long coordinate edge matrix
with last coordinate (2j-1)L_i/2, Q=T^-T diag(-1,1,1,0) T^-1, w=T^-T e4.
The short edge is boundary data hence w^T H_i w=0 for every i. Four-volumes
are d l h e L_r/24 for duplicated vertex r. Therefore after summing three
sectors the entire EXACT single-segment form is J/d+d D_reg, with local
coordinates ordered (lower horizontal, upper horizontal, slanted).
For the first term the individual contractions are 2 times scaled volume
times w^T H_i Q H_j w; trace-product gives none. Direct summation gives
 J=mu [[1,0,-1],[0,1,-1],[-1,-1,2]],
 mu=e(l²-4h²)/(64 h l)>0.
The nonzero-mean mass of the next form is
 v_c=1^T D_reg 1=e(U+1){c(4h²+l²)²+16h⁴+l⁴}/(64h³l³).
No simplex depends on both horizontal edges; the (1,2) element is zero
even in D_reg. At c=-1/2 this is e(U+1)(l²-4h²)²/(128h³l³)>0 and it
strictly increases with c. At c=-1 it is -e(U+1)/(8hl)<0.

In fact at c=-1 even the *complete finite matrix*, not only its leading
stiffness, is the same universal circle matrix times e/(64hl) on the
two genuinely different vacua. The subleading local D_reg divided by
e/(64hl) is
 [ [-(U²+6U+1),0,U²-1],
   [0,-(U+1)²,U²-1],
   [U²-1,U²-1,-2(U²+1)] ],
and the leading mu divided by this factor is l²-4h²=15 identically.
The finite matrix is nonsingular and has exactly one negative mode for
U=.98 and every n>=3. Indeed the slanted entry is positive; after its
Schur elimination the symbol, divided by its positive t=2 P_D Q_D/G_D,
is 1-cos(theta)-d²Y, where
 Y=8[15(U+1)-d²(U³+U²+U)]/[15+d²(1-U²)]² .
It obeys 0<Y<1.06. Every nonzero mode has 1-cos(theta)>=8/n² by the
chord bound for sin(pi/n), leaving just the single uniform negative
direction. The sign of this *configuration metric* is not the Morse
phase of the Regge action: the absolute induced density has no new phase.
At c>=-1/2 all the configuration metric directions are instead positive
for sufficiently fine n by the positive uniform mass and positive stiffness.

## No put-in-by-hand matching of the two gravity determinants
Let R_flat be the long-clock/short-clock stationary coefficient ratio
of the true action with flat raw-square density. By the exact proportionality
of the complete volume-Hessian matrices, immediately at any n>=3 where
the gravitational saddles are nondegenerate,
 R_(-1)=R_flat [h(l_-) l_- / (h(l_+) l_+)]^n .
At n=4 the independent original box certificate thus gives
 2.167<R_(-1)<2.172; its visibility 2R/(1+R²) is in (.758,.763).

For the entire c family denote the local mixed/diagonal supermetric
entries P_D,Q_D,G_D. Eliminating the slanted lengths gives a uniform
Schur mass m_D=d v_c+O(d³) and nonconstant stiffness t_D=mu/d+O(d).
The first statement follows by subtracting (P_D+Q_D+G_D)²/G_D=O(d³)
from the raw constant total 1^T D 1. Its determinant is therefore
 2(P_D Q_D)^n [T_n(1+m_D/t_D)-1],
the same circle determinant identity as for the original gravity Hessian,
but with independently derived entries. If c>=-1/2 the bracket tends to
cosh(sqrt(2v_c/mu))-1>0. The ratio of the local induced/gravitational
density factors at any actual uniform gravity root simplifies to
 mu/m_action = 5 R/[(1-p)(8 R+12)],  m_action=(1-p) A/(8l).
This function strictly increases with R at fixed p. Hence on the two
distinct roots the larger clock is exponentially favoured. In particular,
at p=.02,
 R_c = C_c (1.08931155347...)^n [1+O(1/n)],
 C_(-1)=1.53686428..., C_(-1/2)=.0712014258... .
The exponential base is the SAME at c=-1 and every c>=-1/2, even though
the induced signature and finite prefactors can differ. None of these
choices gives the noncollapsing unit-symbol canonical-slice result.
This uses finite-dimensional stationary phase first at each n, then
fine-circle asymptotics; there is no fixed-Planck-constant theorem here.

## Becoming close does not erase all measure dependence
Tune the uniform mean to p=p_c(n,0)-tau/n² with fixed tau>0, where
p_c(n,0) is the actual finite Regge fold. Both vacua then exist for
all fine n locally, and
 l_+-l_-=[2 sqrt(2A/F_ll) sqrt(tau)]/n+O(n^-2).
For the action determinant m_n/t_n=O(n^-3) with opposite nonzero leading
constants on the two branches; consequently T_n(1+m_n/t_n)-1 =
n² m_n/t_n [1+O(1/n)] and the ratio of the absolute soft factors tends
to one. This uses the first nonzero Taylor term UNIFORMLY when the
return approaches a parabolic shear, not separate noncritical constants
inserted at an exactly singular point. All relative local products
retain their finite n(l_+-l_-) drift. The actual limiting long/short
ratios and visibility at the specified large-quantum-parameter-first order are
 * raw edge measure: R -> exp(14.37395508 sqrt(tau));
 * c=-1 and c>=-1/2 induced measures: R -> exp(1.286400263 sqrt(tau));
 * unit-symbol canonical spatial composition: R -> 1.
In each case visibility tends to sech(b sqrt(tau)) for the corresponding
exponent b (b=0 in the canonical case). The induced exponent is
 2 sqrt(2A/F_ll) 6l/[R(8R+12)]
by logarithmically differentiating the true local density factor evaluated
at its critical root; the raw one instead has logarithmic derivative
1/l-A_l/A. This distinguishes a near-critical pair from fixed p where
raw and induced contrasts both ultimately vanish. Exactly at coalescence
the isolated-saddle formulas cannot be substituted for the Airy treatment.

Verification: continuum-regge-killing-induced-measure.py 87a09a10... sums
the real sparse squared-length variations in the 12 four-simplices
symbolically, checks all displayed c=-1 entries and its all-n Schur
symbol, and outwardly encloses both fine prefactors, the relative base and
the direct four-layer visibility. The critical derivatives are those
interval-bracketed in continuum-regge-killing-forced-threshold.py. Analytic
proof and exact finite covariance calculation, not a complete Lean theorem
or statement about a general LQG physical scalar product.
