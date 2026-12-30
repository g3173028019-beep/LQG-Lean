[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which microscopic laws are now uniquely selected?

Parameters/boxes as in continuum-han-log-pressure.md. Distinguish the
positive law of |W| from the original signed path integral.

* Under |W| the full fixed-lattice-unit SU(2) link and boost law
  has a UNIQUE weak limit: the low-temperature translation-invariant
  4D Z₂ Wilson curvature law with defect activity q=|eta(t)|, lifted
  by independent Haar vertex gauges; boosts at the origin. Not merely
  flat modulo center or a subsequential Gibbs specification.
* Under signed W/Z the preceding local center heat-bath and projective
  uniqueness still apply. One specific bounded, gauge-invariant
  fundamental defect probe on any chosen plaquette now has a uniquely
  determined strictly positive limit even for this signed vacuum.
  No blanket positivity/uniqueness claim for every signed center observable.

## Positive absolute law and signed fundamental diagnostic

Let Γ be the sum of the capped squared site diameters and measured
compact-face center distances squared (with bounded constants as
needed). For small c>0, the |W| integral tilted by exp(c m Γ) has the
same −15 log m + o(log m) leading density as the untilted absolute
law. Indeed d([U_p],1)^2 ≤ C(1−|τ_p|+Σ_v min(D_v,1)^2) and a fixed
fraction of the angular/radial face exponents pays the exponential:
max(50/51,|τ|)≤exp(−c₁(1−|τ|)); in a site at least one physical
edge has rapidity ≥D/2, hence Q_rad≤exp(−c₂ min(D,1)^2).
Fractions left over still give the full m^(−15+o(1)) pivot/Haar bound;
lower denominator ≥signed Z. Positive Jensen bounds E_abs[Γ]/V
by o(log m/m). Translation invariance and finitely many orientations
give the same upper for each site/face individually. In particular
the same local orbit-kernel proof in continuum-han-center-heat-bath.md
works for |W| and any fixed bounded test with residual o(log m/m).
No chessboard positivity for |W| and no full-volume smallness assumed.

Let p be any single face, e a boundary link. In its two-element flip
orbit, define D_p(X)=c 1_{sigma_p=-1}/P_q(sigma_p=-1 | orbit),
where the elementary heat bath gives the denominator using the actual
other five incident face signs and c=q^6/(1+q^6). It lies in [c,1−c],
so 0≤D_p≤1. The orbit average K_{e}D_p=c pointwise. For signed W,
every bounded local flip-invariant spectator H therefore gives
I_m(H D_p)=c I_m(H)+O_ε(m^(−1+ε)). Thus the absolutely bounded actual
gauge-invariant detector has limit c>0 from a signed integration,
and the signed local variation on one negative face is at least c−o(1).
Multiple detectors on disjoint stars factor to the product of c's.
For |W| the *unweighted* negative probability itself lies in
[c−o(1),1−c+o(1)]. These claims do not interchange the two laws.

## From positive subsequence to a unique center Gibbs law

Compact link-space gives local weak subsequences of |W|; the boost
bound gives zero boosts in each limit. All plaquettes lie at ±I;
the compact local gauge Ward survives, hence sigma_p is continuous
on this support (trace-zero set has no limit mass).
The physical finite-orbit estimates pass to these limit laws on
bounded continuous tests, and then by measure uniqueness to bounded
local Borel tests; they include arbitrary flip-invariant spectators.
On Z⁴ the projective field is flat; gauge along a spanning tree and
its remaining SU(2) links are ±1. The plaquette 2-cocycle is their
coboundary and determines this representative up to vertex signs.
Lifting the flux by independent Haar vertex Z₂ signs defines an
ordinary edge-space probability measure independent of choice of
representative, and translation invariant. The lift inherits the
finite-set Wilson Gibbs specifications: changing a finite set of link
bits changes the fixed-tree representative only by those same flips
and a vertex gauge, absorbed by Haar. Conditional-on-outside equalities
follow from the heat-bath identity with the outside cylinder included
in F and the monotone class theorem. A local edge test averaged over
vertex gauges depends only on fluxes in a finite rectangular filling.
Conversely after determining the flux law the exact SU(2) tree Ward
reconstructs the entire original compact limit by independent SU(2)
Haar vertex frames (no need to choose a global measurable SO(3) lift).
This argument does not assume unique Gibbs states for arbitrary pinning.

**Why translation-invariant flux averages are unique here.**
Stock HanCenterActivityBand checks exact rational enclosures on the
whole t-band: the two-species residue uses z₂=9/(4t^5), z₅=9/t^32,
probe=(1,−1/t,−t), and step_z f(r)=[f(r)+z f(r+1)+z² f(r+2)]/
(1+z+z²) mod 3. The independently established tail bound is 8·10^-7,
positive denominator ≥1/2. Outward rational interval arithmetic yields
q<1/50000, for all t in band (q=0 excluded by hypothesis).
The following cluster and convexity arguments apply safely on |q|<1/10000.

Take a free contractible cube and sum over edge signs. All cube-closed
plaquette subsets are exact; each has 2^(|vertices|−1) edge preimages.
Decompose the negative plaquettes into connected sheets, adjoining
plaquettes incident on one common cube (degree ≤20). Sheets can end
at a free boundary but satisfy every interior cube constraint.
On disjoint nonadjacent components both closure and weights factor.
For any fixed bounded cylinder φ of the flux add x times its
translation sum to the energy exponent. Expand, apart from a constant
empty-background factor, ∏_y(1+g_y), where
g_y=exp[x(φ_y(A)−φ_y(empty))]−1. Each active mark has |g_y|≤Cφ|x|
for |x|≤1 and must meet a selected plaquette in its finite support D+y.
Use a graph on plaquettes and marks, with original plaquette adjacencies,
edges between each mark and ALL plaquettes of its translated probe
support, and no mark-mark edges. A marked support thus splits into
connected components, factorizing integrands exactly, including any
number of mutually overlapping observation windows. Each polymer with
n plaquettes and s marks has activity bounded by |q|^n(Cφ|x|)^s;
disjoint nonadjacent polymers are compatible.

Here are uniform constants avoiding an erroneous small-q requirement
depending on the arbitrarily long probe diameter. Each mark meets
at most K=max(1,|D|) plaquettes; each plaquette meets at most K marks.
Use penalty a(P)=n+Ks. Sum of |activity| exp(a(P)) for connected sets
through a specified root is bounded by the usual rooted-subtree
recursion: T_p≤ e|q| exp(20 T_p+K T_y);
T_y≤e^K Cφ|x| exp(K T_p). These inequalities hold inductively for
the partial-depth majorants starting at zero: every connected set
has at least one spanning tree, and unfolding branches into independent
neighbor sets is only an upper bound. T_p=1/100, T_y=1/[100(K+1)]
are supersolutions for all sufficiently small complex |x| (depending
on K, φ), uniformly for |q|≤1/10000. Consequently the incompatible
polymer sum for P is at most
n(21 T_p+K T_y)+s(T_y+K T_p)≤a(P).
The Kotecký–Preiss expansion (https://doi.org/10.1007/BF01211762)
converges absolutely with slack. Anchoring a cluster at a plaquette
or mark and exhausting cubes gives a pressure analytic in x near
zero; exponentially controlled large clusters do not contribute to
the boundary density. This explicitly handles arbitrary cylinder
perturbations, not just a scalar-temperature derivative.

Finally, for any exterior b of an edge-spin cube, replacing it by
free/plus boundary changes the log partition by O_{q,φ,x}(boundary
size) uniformly, for real x near zero: bounded finite-range Boltzmann
cost per touched term, plus any boundary-edge entropy. Conditional
pressure at fixed b is convex in x. Its derivative at zero is the
conditional spatial average of φ. Upper/lower h-secants, the uniform
boundary squeeze, followed by h↓0, force that spatial average to the
same p'(0) for EVERY exterior. In a translation-invariant infinite
Gibbs measure, averaging its conditioning now identifies its fixed
local expectation with p'(0). Apply to every local flux cylinder:
there is just one translation-invariant flux law. This proves whole
sequence selection for the actual positive |W| model; does not assume
all nontranslation-invariant/interface states coincide. Taking
bounded observables at fixed m→∞ is not a macroscopic contour limit.

## Independently measured first local coefficients

For the resulting positive law the probability that a fixed
plaquette is negative is the logarithmic q derivative of the
relative pressure per plaquette (rotation invariance now follows from
uniqueness). Minimal closed dual surfaces have six faces, the six-face
stars about primal links. Four contain a given plaquette, so the
first nonzero density term is 4 q^6. At size ten the two elementary
stars must meet in exactly one common plaquette, whose copies cancel,
by the size classification in Forsström–Viklund Lemma 2.5,
https://doi.org/10.1093/imrn/rnaf163 . To contain the marked plaquette
exactly one original link e must be in its four-edge boundary. It
has FIVE other incident squares, each with three choices of the
second edge. Thus 4×5×3=60 distinct ten-face supports, not 56.
The count is checked on actual integer cubical coordinates, including
deduplication of the ordered lists of flux plaquettes:
HanCenterSurfaceCensus (6e200269) finds 20 parallel and 40 corner
pairs. Each dual union of two cubes joined along one face has a
connected bounding surface. Every cluster with two polymers has
at least 12 plaquettes counted with multiplicity; odd finite closed
surface area is impossible here as each generating star has even area.
Thus on the certified small-q domain the positive-law defect density
has expansion 4 q^6+60 q^10+O(q^12), or
E_abs Re tr(U_p)/2 → 1−8q^6−120q^10+O(q^12).
The small-q expansion is after m→∞, not a finite-m numerical measurement
of a signal of order q^6. In the conventions of the reference
q=e^(−4β_FV) because it sums both plaquette orientations.

Narrow source check only: for a unit square FV Lemma 4.5 itself gives
6(4−1)·4−2·4−2·2=60 (four unordered corners, TWO opposite parallel
pairs). Their ensuing Eq. (30) prints 24(4−1)−16=56. Correspondingly
their printed second pressure coefficient per plaquette is 28/5
rather than 60/10=6 in dimension four. This does not challenge the
cluster expansion, the perimeter law or its large-loop classification.
No claim about priority or absence of a published correction is made.

Stock leaves HanCenterActivityBand (733a11ec), HanCenterSurfaceCensus
(6e200269), HanCenterCalibratedProbe (c93bf06b) verify the indicated
finite arithmetic, exact enumeration and calibration. The real
analysis and external cluster theorem are not kernel-checked here.

Version-level check: Malin Palö Forsström & Fredrik Viklund, *Free Energy
and Quark Potential in Ising Lattice Gauge Theory via Cluster Expansions*,
International Mathematics Research Notices 2025(12), rnaf163,
DOI https://doi.org/10.1093/imrn/rnaf163 .
In the publisher's PDF, Proof of Theorem 1.1, Eq. (30) (middle pp. 20–21)
has the coefficient 24(d−1)−16; the same PDF's Lemma 4.5 gives
6(d−1)ℓ−2ℓ_c−2ℓ_b, hence 60, not 56. The matching arXiv version
is https://arxiv.org/html/2304.08286v2#S5.E4 , 8 July 2023, where
the erroneous numerical specialization is numbered (5.4), not (30);
its Lemma 4.5 proof even splits into parallel 2(d−1)ℓ−2ℓ_b=20 and
nonparallel 4(d−1)ℓ−2ℓ_c=40. The geometry above checks those two
sectors without relying on either paper formula. This is an
interior elementary square in four dimensions, free-box bulk
thermodynamic pressure, a single vortex of ten positive-oriented
plaquettes, q=e^(−4β_FV). All statements concern this coefficient.
