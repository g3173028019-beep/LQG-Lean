[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Signed physical Han boxes: no negative mass on fixed local marginals in the limit

Han's original real signed regulator, A=3m+1, fixed real gamma, same band
of t with 0<q=|eta(t)|<1/50000. All four even periods grow on the physical
scale. These are not mesoscopic boxes, and the following signed local
claim is stronger than small absolute defect density or positivity of
the partition. Put V=number of sites. First,

  log(Z_abs(B)/Z(B))/V = o(1).

The right side is NOT divided by log m. Consequently, for EVERY fixed
lattice patch D, the Jordan negative mass of the original normalized
signed pushforward satisfies

  nu_(m,D)^-(all) <= [exp(16 |D| log(Z_abs/Z)/V)-1]/2 = o(1).

This applies to all bounded tests of the ACTUAL local configurations
and after any m-dependent measurable local readout. It need not hold
on a D that grows with m. There is no claim that the FULL physical
partition has average sign tending to 1, or that R(2B) does not collapse.

## Absolute integral upper at the full finite intensive precision

The signed finite bulk constant was derived on the slowly growing
positive-sign seed in continuum-han-finite-bulk-counterterm.md. That
constant is trivially a lower bound for (log Z_abs)/V+15 log m. For
the nontrivial upper, choose even L ~ (log m)^2. In each physical
direction partition the sites into disjoint intervals of sizes between
L and 2L; remainders are absorbed, since all four total periods >> L.
Call a plaquette internal if its four vertices lie in one cartesian
block, crossing otherwise. There are O(V/L) crossing faces. No
subdivision of Haar variables, no four-torus sewing hypothesis.

Keep all internal |W_p| unchanged. For each crossing square use ONLY
the existing true simultaneous radial bound
  |W_p| <= K product_(v in p) k(r_(v,p)) q_rad(r_(v,p))^m.
Here q_rad is the cutoff majorant in continuum-han-log-pressure.md
(not the center activity q). The cap k depends only on the angle
between the TWO boost slots at that corner in H^3; both slots belong
to its vertex. Charge each such factor to the block of its vertex.
The compact links between blocks now integrate to one. The remaining
inequality factors into independent OPEN block integrals, apart
from K^O(V/L). This explicit apportionment is necessary: dropping the
crossing faces without paying their caps can give an infinite boost
integral at the boundary.

On a single resulting block of dimensions in [L,2L], keep radial
and angular fractions in its INTERNAL faces as in the true compact
pivot upper bound. At all vertices, including edges and corners of
the block, the crossing-corner factors synthesize the missing actual
radial cap factors, so every one of the seven H^3 integrals is
controlled. Internal (time,i) rows give at least 3 V_block-O(L^3)
descending-layer Haar pivots. Leaving fixed fractions to penalize
a site diameter or an INTERNAL face gap greater than
r=(log m)^5/sqrt(m) gives the absolute bad-piece upper

  m^(-15 V_block) exp(-c(log m)^10 + O(V_block + L^3 log m)).

The O(log V_block) possible marked locations have been absorbed. Here
V_block<=16L^4. Costs from the absence of angular constraints across
cuts are therefore truly subleading. This bound suffices compared to
any fixed per-site exponential times m^(-15 V_block), without invoking
a good event for the whole enormous physical torus.

On the block good set integrate by the open-box upper from the finite
counterterm proof: dress the compact phases exactly, gauge an open
tree, use the two central compact charts with their full physical
magnetic and high-spin coefficients. Boundary crossing factors may
now be dropped at a bounded cost per crossing corner; all boundary
boosts are in their polylogarithmic chart here. Interior vertices have
the complete pinned Gaussian star. The free compact Gaussian, the
Z2 flux partition, the interior boost determinant and the true Haar
constants give the previously computed finite bulk constant C(t,gamma).
All per-site errors go to zero UNIFORMLY for aspect in [1,2] (product
interval Laplacian spectra, polylog chart errors, and O(log m/L) cuts).
This proves the matching upper. Combined with the existing independent
signed seed/true clock lower on the PHYSICAL box yields the o(1) log
ratio per site. No reflection positivity of |W| was assumed.

## From an intensive sign estimate to positivity on all local patches

For any real bounded |F|<=1 carried inside the rectangle D, reflect
and double in each of the four directions using the ORIGINAL signed
clock OS form. The established non-dyadic packing produces at least
M>=V/(16|D|) copies. After the signed Schwarz steps,
 |nu(F)|^M <= nu(product of mirrored F) <= Z_abs/Z.
Taking the exact supremum over all local bounded tests gives
||nu_D||_TV<=exp(16|D| log(Z_abs/Z)/V). Borel tests follow by
regularity on the finite-dimensional local variable space; complex
tests are unnecessary in the real Jordan variation. Since nu_D(1)=1
and ||nu_D||_TV=1+2nu_D^-(all), the displayed o(1) follows. Thus
every subsequential collection of consistent finite-dimensional
local limits is a true probability law. This step would fail with
only O(1), rather than o(1), per-site free-energy disagreement.

## Actual unscaled signed compact law is now determined

The signed heat bath in continuum-han-center-heat-bath.md, the
projective patch limit and the tree-Haar Ward all applied to the
original regulator already. Previously it was illegitimate to apply
probabilistic Gibbs uniqueness to a potentially signed limit; the
local Jordan estimate removes precisely that obstruction. Tightness,
TI, all finite center specifications, and the rigorously small
activity in continuum-han-center-gibbs-limit.md now give on the
exponentially large physical boxes:

* All seven boosts shrink to the pinned origin on any fixed patch.
* For the signed SU(2) links, sample the unique translation-invariant
  Z2 curvature state at q, then attach independent Haar SU(2) vertex
  gauges. This gives the entire unscaled limiting law, including
  gauge-variant finite link tests. Both the signed and |W| models
  have this same weak local limit; their full microscopic finite-m
  local TV distance to one another is not asserted by weak uniqueness.
* In particular the original signed single-plaquette probability of a
  negative nearest center now tends to the actual Z2 density
  4 q^6 + 60 q^10 + O(q^12); this is a low-activity series, not the
  exact answer 4q^6. The sign test is continuous on the limiting
  plus/minus-center support. The 60 is per distinguished plaquette,
  verified separately against published conventions in the earlier
  center note. No literature result about other observables is being
  overturned.

Stock HanPhysicalSignDissemination (a1589185) checks the cubic cuts,
24-corner count, local Jordan and reflection-density algebra;
the integral bound, Gibbs identification and limiting probabilities
are analytic joins to the prior physical leaves, not kernel proofs of
the whole Han model.
