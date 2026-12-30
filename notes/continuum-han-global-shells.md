[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full physical signed vacuum: typical action shell and exponential cost of the all-plus saddle

Han's real regulator, fixed t,gamma, q=|eta(t)|>0 in the project
band and genuine exponentially large even physical boxes, V sites.
These are global estimates on the ENTIRE absolute variation divided
by the actual SIGNED partition, not only on fixed-patch pushforwards.
At a face let u_p=m(1-|tau_p|) from the actual compressed fundamental.
Define extensive random variables
 U=sum_p u_p,
 B=(1+gamma²)m/4 sum_(v;24 unordered genuine corners ab)
                   min(d_H(B_(v,a),B_(v,b)),1)²,
 K=U-B,   N=number of negative compact nearest-center faces.
B is a bounded-at-fixed-m intrinsic local site action, invariant
under repinning, slot reflection and all compact gauges. K need not
be nonnegative pointwise at finite m. Let r(q) be the actual center-
flux density PER PLAQUETTE, and P(q) its relative pressure per site.
Then the whole true integral may be restricted to
 |B/V-21/2|<epsilon, |K/V-9/2|<epsilon, |N/V-6r(q)|<epsilon.
On the excluded region E one has
  (1/Z) integral_E |W| <= C_epsilon exp(-c_epsilon V)
for every fixed epsilon>0, everywhere on sufficiently refined full
physical boxes. Thus the restriction alters the actual measurable
double ratio Z(2C)/Z(C)^16 only by relative O(exp(-c|C|)), even if its
own unfiltered limit has not been determined. On these globally
typical configurations the true fundamental loss per site is 15.
This is an absolute bound ON THE BAD SET; it does not make the
remaining full signed measure globally positive.

## Local finite-counterterm comparison with actual joint sources

For small real r,s,h the logarithmic modulus transform at speed V is
 lim (1/V) log[ integral |W| exp(rK+sB+hN) / Z ]
 = -(9/2)log(1-r) -(21/2)log(1-s) + P(q e^h)-P(q).
Only the numerator in THIS identity is the modulus. Why it holds:
write rK+sB=rU+(s-r)B. The true angular cap pays for a fixed small
positive r through max(50/51,|tau|)^m<=exp[-a m(1-|tau|)];
each positive boost term is likewise paid by the true radial cap.
The face sign factor costs at most exp(|h|) per face. The open
polylog-block upper therefore still apportionably retains every
crossing-corner boost cap; the mark penalty and full Gaussian powers
remain. On its good chart, each site distance equals its Euclidean
normal-coordinate difference to quadratic order with cubic remainder.
The chart source separately rescales the true 21 boost and 9 compact
bulk Gaussian dimensions by 1-s and 1-r, while changing the true
weight of a negative face from q to q exp(h). No change occurs in
the true Haar or curl determinants. For h near 0 all center
pressures are in the analytic small-activity domain. This gives the
upper using the true signed finite constant in the denominator.

For a matching ABSOLUTE lower on the physical torus, partition into
cells of comparable even or odd sizes L~(log m)^2; fix one tree per
cell including a tree of its boundary shell. Put all intercell
links and non-tree shell tangents in +I balls of radius m^(-1).
The average log-Haar cost is O(log m/L). Integrate the relative
center cochains and Gaussian chords on each cell, and the full
boost stars. Crossing faces see only shell/intercell tangents and
are near the plus center, while their boost quadratic terms remain
included. The resulting product lower has exactly the same relative-
box determinant and bulk center pressure as the upper. There is no
claim that this restricted domain has nonnegligible probability.
Only its intensive rate and positive integrand matter. The local
pointwise good-chart error o(1) in log density is uniform over the
whole physical torus, so it is safe even for V exponential. This
also works at any fixed h<0 for the center-only upper, since q exp(h)>0.

Differentiate the explicit limiting modulus log transform AT ZERO
only after obtaining it. P is analytic and q P'(q)=6r(q) by the
positive center Gibbs pressure identity. Exponential Markov applied
to the absolute numerator at a small source of the needed sign gives
the joint concentration and the stated removal from R. An explicit
one-variable upper for U/V near its mean is the Chernoff rate
 I(x)=x-15-15log(x/15), x near 15, from -(15)log(1-s).
This is an upper for bad total variation of the true measure, not a
lower for every UNweighted signed shell by a probabilistic change
of measure. The positive modulus model also has the usual exposed-
slope lower around interior source tilts, but it is not needed here.

## The all-plus peak is exponentially subdominant in the original problem

Choose fixed good tolerances small enough that on a plus central
face every actual signed occupation factor is positive. On the set
E_+ where ALL plaquettes are in that good plus tube and all the
incident boost diameters meet the tolerance, the original W>=0.
The following rate is sharp:
 lim (1/V)log[ integral_(E_+) W / Z ] = -P(q) <0.
The upper, even without the good-tube restriction, follows for the
absolute mass of N=0 by exp(h N), taking m->infinity at FIXED h<0,
then h->minus infinity; P(0)=0. For the lower use the same relative
open-cell/positive crossing construction but set all internal sign
bits to plus. Its one center configuration replaces the positive
center pressure by zero. All retained charts, with their polylog
Gaussian truncation, are truly inside E_+ eventually. This gives
the matching signed mass on E_+. Strict positivity P(q)>0 also
follows WITHOUT relying on a small-q coefficient: choose a bulk
density >=1/81+o(1) of well-separated unit edges on the 3Z^4
sublattice. Their elementary six-face coboundaries have disjoint
supports and every subset is an allowed different closed center
flux. The relative partition is at least (1+q^6)^(V/81+o(V)).
Thus the natural all-identity-plus saddle really loses an extensive
physical factor, although its loss cancels to leading order between
the boxes in the ratio. The full center pressure starts
4q^6+36q^10+O(q^12); do not keep just that truncation in an
exponent of an exponentially large V.

## A genuinely SIGNED generating function survives for a global site tilt

For B alone, not the generic face sources above, even the numerator
may be kept signed:
 lim (1/V) log[ integral W exp(sB) / Z ] = -(21/2)log(1-s)
for all real |s| in some fixed neighborhood of zero. The cumulant-
generating pressure here concerns the ORIGINAL physical partition
deformed by an intrinsic, reflection-invariant vertex weight.

Proof of the missing signed lower: the per-site factor exp(s B_v)
is positive and reflection invariant. It multiplies the one-layer
matrix integrand (bounded at each finite m), so its genuine finite
transfer remains Hermitian under every one of the four clock cuts.
Do NOT simply reuse the old one-period nuclear bound: the source
need not separate the two temporal half-slots. Instead use
 ||T_s||_HS²=Tr T_s²=Z_s(clock 2)<=Z_abs,s(clock 2)<=C^(2S)
for S transverse sites. The retained original radial caps pay the
small source even on a two-slice periodic box, uniformly in m.
On a long even seed of side L~(log m)^2, the finite-volume sign
comparison and open/relative determinant argument work unchanged
because the tilt is positive and the good chart still has the same
true signs; its finite rate shifts by -(21/2)log(1-s).
One clock replacement uses
 Z_s(L)<=rho(T_s)^(L-2) ||T_s||_HS²,
 Z_s(new even period)>=rho(T_s)^(new period).
Across four genuine cuts the per-site log loss is only O(log m/L).
The preceding physical-box modulus upper gives the matching cap.
This proves the signed transform without assuming signed Jensen
convexity, analytic continuation, or a positive one-step transfer.
In the resulting tilted physical state the same absolute comparison
concentrates B/V about (21/2)/(1-s); K/V and the center density keep
their stated means. A central-limit theorem for the full signed action
or the R(2B) limit is not implied.

HanPhysicalBulkShell 55f3aaab checks the actual two-clock spectral
power comparison and double-ratio error algebra. The full-cell
Laplace and signed transfer comparisons are detailed analytic joins.
