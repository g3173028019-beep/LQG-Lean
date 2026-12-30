[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical-area signed Wilson readout on ALL even period roundings

This removes the 2b divisibility condition from continuum-han-
physical-area-wilson.md. Same original signed vacuum, q>0, fixed
half-integer j, true compact or compressed Lorentzian path. All
physical periods even and tending to infinity at the normal fixed
physical lengths; rectangular aspect ratios are consequently bounded.
For a contractible axis rectangle fitting strictly in the physical
torus, regardless of divisibility by ANY long tile width,
  |<normalized W(C)>_signed| <= C exp(-c Perimeter_lattice(C))
when both sides are at least 3b and the enclosing rectangle leaves
3b of wrap clearance. In particular the bare center-odd physical
rectangle tends to zero on the full chosen cutoff sequence. This
does not require even counts of long tiles or a power-of-two subsequence.
The pure-vacuum R(2B), string tension and renormalized line remain open.

## Two transverse directions absorb the noncommensurate seam cost

Call x,y the contour axes, n_x,n_y the actual periods, and set
N_perp=n_z n_t. Factor the contour into matrices of b-by-b SITE
cells in its plane (not b-by-b-by-b-by-b). Align residual strips of
width <b at each periodic x,y wrap OUTSIDE the whole rectangle and
keep its two rails away from the cell edges perpendicular to them,
as in the previous note. Macroscopic clearance permits both: one can
move the periodic cut by a bounded number of sites to tune its residue.
After the cyclic color expansion fix one resulting scalar product F
of entry labels; it is supported in ONE z,t plane. Apply the mixed
signed chessboard only in z,t, with unit-thickness tiles (an even
number even when n_z,n_t are not multiples of b). It gives
 |I(F)|^N_perp <= |I(F replicated on every transverse plane)|.
The reflected copies per parity are the genuine physical reflected
site coordinates. Keeping the two transverse powers until the END
is essential. Replicating an irregular longitudinal slab first
could incur an uncontrolled interface cost compared to the perimeter.

## Honest block kernels and fractional Hölder for an irregular period

Along x the finite genuine seam feature transfer is T; in notation
of HanMicroscopicTransferMatrix its one-layer matrix is the integral
of the actual oneRow. A bounded function f of b consecutive complete
slices, including ALL the transverse replicated tile factors in that
slab, gives a finite matrix K_f by integrating f times the ordered
product of these b oneRows and contracting the b-1 internal indices.
This is absolutely integrable by the existing one-layer entry bounds
and product Haar measure. Empty insertion gives T^b. Reversing the
order and mirroring all sites gives the conjugate transpose K_f^*:
apply the actual row_real_reverse and the measure-preserving mirror
to each of the b integration variables. This also holds for real
scalar entry labels that transform nontrivially under a mirror;
the canonical reflected labels are the correct ones. Products of
slabs contract to the trace of their ordered matrix product by the
true finite feature expansion and Fubini. None of the K_f need be
positive, normal, or commuting.

Let k=floor(n_x/b) and r=n_x-kb. The r residual sites carry no
insertion. Put p_x=n_x/b (real, not rounded). Schatten Hölder on
the actual finite matrices, with exponent p_x for each b-block and
n_x/r for the residual block T^r when r>0, gives for the NORMALIZED
replicated insertion
  |I(product)| <= product_(i<=k) [ tr |K_i|^p_x / Z(n_x) ]^(1/p_x).
Indeed ||T^r||_(n_x/r)=Z(n_x)^(r/n_x) because the clock is even
and T Hermitian; all empty b-block norms give 1 after normalization.
Put k_-=2 floor(p_x/2), k_+=k_-+2 and theta=(p_x-k_-)/2.
Log convexity of the trace of positive singular-value powers gives
 tr |K_i|^p_x <= (tr |K_i|^k_-)^(1-theta) (tr |K_i|^k_+)^theta .
The two terms on the right are EXACT unnormalized signed integrals
on boxes of x-length n_x^-=b k_-, n_x^+=b k_+, with i's slab and
its mirror alternating. This follows from (K_i^* K_i)^{k_±/2},
not from comparing the signs of integrands. Apply the identical
procedure in y on either enlarged/reduced x-box and the original
y period. The y residual strip remains empty after x replication.
Its neighbors n_y^± are also within 2b of n_y. All transverse periods
remain EVEN and unchanged.

The vacuum comparison penalty in x is bounded explicitly. Write
D_x=Z(n_x^-)^(1-theta) Z(n_x^+)^theta/Z(n_x). For fixed transverse
site count S=n_y N_perp set
 g(v)=log tr |T|^v-v log rho(T).
It is decreasing, nonnegative and convex for v>=1; the previous
physical cut estimate gives g(1)<=CS, uniformly also on the nearby
physical boxes (their largest transverse length dominates log m).
For v within 2b of n_x, a left secant from v/2 bounds the magnitude
of any slope of g by 2CS/v. Thus
 0<=log D_x<=C b S/n_x.
The linear term v log rho cancels by interpolation. Summed over all
slabs with coefficient 1/p_x this same bound suffices since k<=p_x;
empty slabs only decrease it. After taking the N_perp-th root this
is O(b n_y/n_x), and doing the analogous comparison in y at the
two nearby x-lengths costs O(b (n_x+2b)/n_y). Both are bounded
constants for the prescribed physical aspect. No surface free-energy
limit, Hessian bound for p_m, or uniform finite-volume spectral gap.

## Final repeated tile and the long path

On the fully disseminated x±,y± boxes each real scalar entry label
is repeated N=k_±^x k_±^y N_perp times; tiles now have shape
b by b by 1 by 1. For a straight label pick its b-4 internal edges
only on z-even, t-even planes. This leaves at least (b-4)N/4 true
pairwise disjoint six-face stars even though individual stars can
project into the adjacent transverse plane. No OTHER tile's matrix
uses one of these selected LINK half-slots; only the original
integrand sees its affected plaquettes. The original independent
center sums and rare bad-star exponent therefore give
 H_f^(1/N)<=2 exp[-c0(b-4)] uniformly (the constant loses at most
a fixed factor four). Here V/N=b² and the intensive sign penalty
is o(1) for fixed b. Corners cost <=2 and empties exactly one.

In passing both interpolations the coefficient of each individual
tile seminorm after the transverse root is EXACTLY one. Indeed for
each axis the two weights average their even replica counts to
p_x or p_y; dividing by p_x p_y and expanding the four products
of weights yields one. This remains true for normalized mirrored
color labels since the bounds above hold uniformly for all four
canonical orientations and neighboring periods. One may use product
inequalities with a positive regularization when a trace vanishes.
Thus the scalar contour term has precisely the former sparse
perimeter cost, times only the bounded vacuum factor derived above,
not exp(o(1)*area). Sum the cyclic (2d)^K real/color words and fix
b large relative to log(4d)/c0 as before. This proves the assertion
for every even physical rounding.

HanEvenRoundingWilson 1ccbdc06 verifies ordered row reversal and the
two-axis fractional coefficient. The actual one-slice transfer/Gram
is the existing unmodified Han construction; matrix Hölder, measured
cut estimate, genuine signed orbit and finite-physical-box assembly
are analytic, not all one kernel theorem.
