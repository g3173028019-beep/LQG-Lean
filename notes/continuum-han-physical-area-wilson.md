[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true finite-physical-area Wilson readout (compatible even rounding)

**Original signed Han, not |W|, not a Z2 substitute.** Fix t in the
stated band with q>0, real gamma and any fixed half-integer spin j.
There exist c,C>0 and a fixed integer tile side b (possibly huge)
such that on all sufficiently refined physical four-tori with all
periods multiples of 2b, a contractible axis-aligned rectangular
loop of both side lengths >=3b and leaving collars of 3b around the
periodic wrap obeys
  |<normalized trace W(C)>_signed| <= C exp[-c Perimeter_lattice(C)].
This applies both to the ordinary compact link Wilson holonomy and
to the measured trace of the cyclic product of original compressed
Lorentzian wedges in spin j on the contour. The latter need not be
a unitary holonomy but its matrices are contractions. In particular
BOTH sides can now have fixed NONZERO PHYSICAL lengths: the bare
fundamental readout goes to zero. Any prescribed physical rectangular
torus and loop fitting strictly inside admit such a compatible
rounding changing lengths by O(b a_m), with a_m the spacing. The
earlier one-physical-side strip bound on arbitrary even periods still
applies. We have not at this point extended the two-physical-side
proof to all noncommensurate roundings.

This is dephasing of a BARE center-charged line, not a nonzero string
tension, an area-law lower bound, a perimeter-renormalized continuum
Wilson value, or physical noncollapse of the vacuum double-box ratio.
In particular the statement is an upper in perimeter, not an equality
for its limiting exponent.

## Why producing a long thin strip alone was insufficient

Reflecting one whole k-by-w rectangle as a single bounded insertion
pays the signed/absolute log-pressure density multiplied by its
enclosed area. This fails for w of fixed nonzero physical width.
Conversely, expanding a color trace along INDIVIDUAL links can cost
(2j+1)^Perimeter, swamping the possibly tiny actual center damping.
Instead keep one matrix product per long straight cell visit, then
use the MIXED true signed chessboard on the sparse set of visits.
The empty tiles contribute exactly one.

In the actual half-frame variables write g_(v,a) for a pinned
Lorentz slot and K_(v,a) for its compact polar rotation. The original
compact path can be grouped cyclically into unitary matrices
 pi_j(K_(v,in)^(-1) K_(v,out)) at visited SITES: adjoining half-frame
rotations contract to the full physical link. The analogous physical
compressed factor is Phi_j(g_(v,in)^(-1)g_(v,out)) at that same vertex.
Thus cuts between adjacent tile sites do not split or duplicate any
matrix. At fixed fields all these matrices have operator norm <=1.
A center flip of an internal contour link can equally be made on one
of its two UNPINNED half-slots, choosing the other endpoint when
necessary. It is a true Haar-preserving sign change. In either
construction a product whose contour traverses that link once picks
up (-1)^(2j)=-1 in EVERY matrix entry, with the other contour factors
unchanged. Under reflection/repinning a common extra center factor
from a flipped new anchor multiplies all slots at the site; in each
IN/OUT pair that common sign cancels. Reversals and complex
conjugation likewise preserve center-odd parity.

Tile by b^4 SITES. Translate the grid so the two rails along each
axis stay at least two sites from cuts in their transverse directions:
in any one coordinate only finitely many residues are forbidden by
the two parallel rails, so b sufficiently large permits this. The
other two transverse coordinates are positioned similarly. Since
opposite rails are >=3b apart with adequate wrap clearance, a visited
tile has one contiguous segment of the contour; only the four corner
tiles need special treatment. Every noncorner visited tile contains
precisely b consecutive sites in one straight direction and at least
b-4 internal odd links whose incident six-face stars stay strictly
inside the tile. These stars are disjoint as proved for the strip.
The corner tiles together account for at most 8b contour sites.

## A strict bound for straight tile labels

Write N=V/b^4 for the even per-axis checker grid's total tile count.
For any real or imaginary part f of an entry of a straight b-site
segment matrix, let H_f=|I(product all mirrored copies of f)|. The
finite mixed reflection estimate of continuum-han-cluster-removal.md
uses the canonical reflected representative per parity tile; any
specific oriented local factor can be pulled back to its own such
label. The label bound below is uniform in its color indices, direction
and location satisfying the above collar condition. All copied segments
remain center-odd on at least b-4 disjoint link stars per tile. On the
homogeneous replicated integral perform independent exact orbit sums
under these J=(b-4)N flips. If at least J/2 stars are good the
integral after cancellation is bounded by
  (1-2epsilon)^(J/2) Z_abs/Z,
using the actual six-face quotient and its sign parity exactly as in
continuum-han-physical-strip-wilson.md; epsilon>0 depends on q,gamma
and the fixed good-chart threshold, not b. With more than J/2 bad
stars, use the independent true angular/radial mass upper
  exp[-a m J + C V + C (V/Lmax)log m].
Here V/J=b^4/(b-4) is fixed BEFORE the m limit and
log(Z_abs/Z)/V=o(1) on these physical boxes. Therefore for some
c0>0 INDEPENDENT of b (the threshold in m CAN depend on b),
  H_f^(1/N) <= 2 exp[-c0 (b-4)].
For a corner tile entry the crude bound only costs
(Z_abs/Z)^(1/N)=exp[b^4 o(1)]<=2 eventually; even this is unnecessary
for an empty label, whose seminorm is exactly one. The application
of the modulus to the W-integral was made AFTER summing center-odd
sign orbits, as in the preceding strip proof.

## Reassemble the genuine color trace, not a product of local traces

If K tiles are visited, a trace of K matrix products of dimension
d=2j+1 is the cyclic sum over d^K internal color words divided by d.
Expand each entry into real/imaginary parts if needed (at most 2^K
terms); coefficients have absolute value <=1. In each resulting
scalar product there is ONE bounded local factor per visited tile,
and one constant per remaining tile. The signed mixed chessboard
inequality bounds its absolute expectation by the PRODUCT of the
corresponding homogeneous seminorms above. The proof uses OS
polarization and extremality on arbitrary even tile grids, not an
assumed pointwise Gibbs positivity or independence of the cells.
Consequently, if K_s is the number of straight tiles, K<=K_s+4,
  |I(W)| <= (4d)^4 [4d exp(-c0 (b-4))]^K_s .
Choose one fixed b large enough that log(4d)<=c0(b-4)/2 and b>=8.
Since Perimeter<=b K_s+8b, this gives the stated perimeter suppression
with constants independent of the macroscopic side lengths. The
order of choices is essential: one need not estimate a physical
continuum surface free energy at exponential lattice width, nor assume
uniformity over all spins or q->0.

Stock HanMacroscopicWilsonContour c0683011 checks genuine cyclic color
word count at tile (rather than link) granularity, common-anchor parity
and perimeter budget; the finite signed mixed reflection/cap assembly
is an analytic argument using the earlier direct physical leaves.
