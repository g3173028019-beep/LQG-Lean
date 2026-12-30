[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Connected off-peak regions in true fixed-physical-size Han boxes

Improvement on continuum-han-hard-veto.md: we no longer need 544 bad
plaquettes to fit inside ONE 4⁴ tile. A tile is now declared bad if
even ONE of its completely internal plaquettes has
|rows δ γ v plane X 0|≤c≤50/51 (the actual compressed fundamental row).
In a fixed tiling by 4⁴ sites the total signed amplitude of configurations
with ANY connected bad-tile component of size ≥544 tends to zero
exponentially relative to Z on the physical four-torus. Connectivity
is via neighboring tiles sharing a face, including wraps across a
periodic boundary. This tests extended connected regions as well
as dense ones. Periods must be multiples of 8 sites but need not
be powers of two. All previously stated couplings/volume assumptions
for the original seven-Lorentz-frame signed lattice integral apply.

Consequently hard deletion of all such configurations from BOTH C and
2C gives R_restricted(2C)/R_original(2C)→1 at fixed physical size.
It is the original complex amplitude (pointwise real in this setup)
integrated with all signs. Neither an absolute-weight mass nor an
unsigned probability is being bounded. A small signed individual
event does not justify a union bound: that would be wrong.

### Mixed moments on a non-dyadic block grid

Let N be the number of congruent tiles, even periods in tile units, and
I(F)=∫WF/Z. For true block indicators X_i, for **arbitrary** A of k
distinct tiles and any r in (max(c,50/51),1), uniformly in volume,

            |I(∏_{i∈A} X_i)| ≤ r^(m k)     (m sufficiently large).

Here X_i is the reflected/translated copy of the same intrinsic
criterion. For an observable requiring J marked complete faces
per tile the exponent is Jmk. Proof: full signed reflection positivity
(HanEvenReflectionPositivity plus translated/spacetime-axis transport)
gives |I(F θG)|²≤I(F θF)I(G θG) for bounded real half observables, by
polarization and the discriminant, including when a diagonal is zero.
The face criterion is invariant under reversal/permutation of block
corners and reanchoring of the Lorentz half slots. Along every cut,
a factor is either the tile insertion or the constant one.

More generally, on a finite pool of mutually compatible reflection
labels let M(σ) denote the absolute integral of one product with a
label at each tile. For label a let H_a=M(constant a). Divide each
local factor a by (H_a+ε)^(1/N). The modulus of each normalized
homogeneous product is ≤1. Take a maximal mixed modulus z over all
labelings, and among maximizers minimize the count d of differently
labelled adjacent bonds. If z>1 the coloring cannot be constant.
The even periodic tile grid is connected, so some disagreeing bond
exists. Cut across it AND the opposite seam, copying the left half
or right half to give σ_L and σ_R. The OS inequality z²≤M_L M_R
forces BOTH new moduli to equal z. Each interior disagreement is
duplicated among the two copies whereas seam bonds become equal,
so d_L+d_R=2(d−number_of_disagreements_on_seams)<2d. Contradiction.
Let ε decrease to zero, obtaining M(σ)≤∏ H_{σ(i)}^(1/N).

In particular H_1=1 for the original normalized signed vacuum.
For the fully disseminated marking every tile has an internal
off-peak plaquette, so nonzero product forces N distinct true marks.
|H_X|≤(K q^m)^N C^V/Z, q=max(c,50/51), using the true marked
Haar envelope on seven noncompact frames per site (no independence,
no artificial Gaussian regulator). With V/N=4⁴ fixed and the existing
uniform signed bulk lower bound log Z/(mV)≥−ε eventually,
H_X^(1/N)≤r^m for any r>q. The general J case works the same way.
Use bounded continuous functions of the minimum internal row modulus
then monotone-in-threshold cutoffs to handle the sharp event by
bounded convergence at fixed finite volume/m. Choose c<c'<r for
the majorant so constants do not depend on smoothing or on A.

### Signed connected-cluster estimate without a positivity loophole

For a Boolean occupation x_i define E(x)=1 if its nearest-neighbor
occupied subgraph has a component with ≥J₀ vertices, 0 otherwise.
Use the UNIQUE finite multilinear expansion E=Σ_A e_A ∏_{i∈A}x_i.
Möbius inversion gives |e_A|≤2^|A| and e_empty=0. If ONE component
of the subgraph induced by A has fewer than J₀ vertices, then e_A=0:
set all outside coordinates to zero as required by the formula for
this coefficient. No subsequent subset of A can connect that short
component to its complement. Turning one of its vertices on or off
can never change E, irrespective of choices at the other sites of A.
The two terms of the corresponding finite difference exactly cancel.

For every potentially contributing A, ALL components of A have size
at least J₀. Hence the mixed estimate yields the deterministic bound

 |I(E)| ≤ Σ_{nonempty A: all comp ≥J₀} (2 r^m)^|A|
        ≤ ∏_{connected γ: |γ|≥J₀} [1+(2r^m)^|γ|] − 1
        ≤ exp{N Σ_{k≥J₀} (2 D² r^m)^k} − 1,     D≤8.

The middle product deliberately overcounts overlapping and adjacent
regions; all terms of this COUNTING bound (not the original measure)
are nonnegative. The number of connected k-sets is ≤N D^(2k−2):
choose a root and deterministic spanning tree in each connected set,
then record the directional walk tracing the tree depth first twice.
Given root and directions, the visited set recovers the whole region;
finite periodic wrapping causes no overcount error. For m large the
geometric series converges and is O(r^(m J₀)) at fixed J₀.
Since log N/m→12π²/11 and 544 log(51/50)>12π²/11, choose r>q close
enough to q to make the right side exponentially small for J₀=544.
This is a sufficient threshold for this estimate, not critical physics.
Z_removed/Z=1−I(E) (positive eventually), giving the relative double
ratio, with no prior convergence of R itself assumed.

The mixed bound also gives deterministic hard masks on k prescribed
blocks, not necessarily adjacent: if X_i records ≥J marks inside a tile,
|I(∏_{S}(1−X_i))−1|≤(1+r^(Jm))^|S|−1 by direct expansion.
Thus physical curves, sheets, hypersurfaces or four-volumes of
respectively O(L), O(L²), O(L³), O(L⁴) chosen tiles admit j=136,272,
408,544 sufficient marks per tile at the same c and length scaling.
These are geometric sampling sets; no Wilson-loop law is asserted.

**Boundaries and audit:** Only complete plaquettes carried by each
fixed tiling count; a chain of arbitrary off-peak plaquettes crossing
tile boundaries is not covered. The theorem concerns the amplitude
of the actual global event, not the total variation restricted to it
or arbitrary global insertions, and it neither controls the remaining
on-peak collective sector nor proves absolute noncollapse, a nonzero
limiting R, or its uniqueness. In addition to earlier model leaves,
HanMixedChessboardExtremum checks the seam disagreement identity and
the finite maximality/Cauchy–Schwarz dissemination. HanRareClusterMobius
checks the exact Boolean expansion, fixing exterior zeros, disappearance
of an irrelevant selected site, and the support-size coefficient bound.
The full finite torus/Haar/reflection-to-continuum composition of the
argument is analytic and has NOT been kernel-checked end to end.
