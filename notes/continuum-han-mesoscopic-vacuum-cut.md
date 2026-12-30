[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Simultaneous hard mesoscopic restriction of the original pressure-free physical box ratio

This is a statement about the ACTUAL finite-box signed double ratio,
not just the absolute action per site. One global action average can
hide arbitrarily mismatched large regions. Here the same true integral
can be restricted to configurations with the measured densities correct
on EVERY tile of a physical box at once; the tolerance even shrinks.
No inference of an IR mass gap or noncollapse/uniqueness of raw R.

**All even physical roundings.** Choose any one of the six orientations
(i,j). In every lattice plane parallel to ij across all transverse
coordinates, make disjoint b×b site tiles, with b an even integer
asymptotic to m². Leave the two remainder strips (<b sites wide)
empty of labels when periods need not divide b. On each full tile
require the averages of (B, D_ij, J_ij), divided by b², to lie within
ε_m=m⁻¹⁄¹⁶⁰ of (21/2, 5/2, r(q)) respectively. B is the actual
clipped site boost action, D_p=m(1−τ_p²)/2 and J_p=(1−τ_p)/2 the true
compressed spin-half losses. Include all B sites and only complete ij
squares. Let Z_good be the original signed integral with EVERY such
tile in EVERY plane passing. On every physical even rounding,
 |Z_good/Z−1| ≤ exp[−c b² ε_m²],
so (Z_good(2C)/Z_good(C)^16)/R_C(2C)=1+O(exp[−c' b² ε_m²]).
This is true for whichever orientation was chosen; six separate
all-rounding cuts are established, not simultaneous intersection of
six incompatible tile grids by a signed union bound. Whenever the
coarse grid is good, the planar averages on ANY axis rectangle with
both side lengths ≥m⁴ are also correct to O(ε_m), including rectangles
straddling a wrap strip: missing boundary tiles carry only O(m b /m⁴)
per-site deterministic error because each marked statistic is ≤Cm
per site. Thus this mask really gives physical spatial homogeneity
in each plane at all such larger scales, though the lattice periods
are exponentially larger than m⁴.

**All six at once on commensurate boxes.** For physical periods all
multiple of 2b, instead use b⁴-site hypercubes; impose the separate
six directional D_ij,J_ij and site B within ε_m on EVERY cube. Then
all these tests can be imposed simultaneously and the above relative
hard-cut error improves to exp[−c b⁴ ε_m²]. All statistics are actual
spin/boost measurements, not assumed Gibbs positivity. Rounded
physical lengths can always be chosen on this subsequence. None of
these assertions says the full *absolute* probability of having any
bad tile is small: the joint conclusion is for signed partition mass.

## Uniform absolute single-source budget on the original signed denominator

Let V be physical volume in sites. For X=B,D_ij or J_ij, with its
own density μ above, uniformly at sufficiently small real t either
sign the true open-cell upper gives
 (1/V)log[∫ |W| exp(t (X−V μ)) / Z] ≤ C t² + C ρ_m,
 ρ_m=m⁻¹⁄⁶⁰ log m.
This is the quantitative physical-strip estimate with actual sources
retained, not a finite-size derivative assumption. In detail take
microcells of side L~m^(1/60), retain radial+angular cap fractions
paying any small positive D or B tilt, and bounded J. The true
single-bad-chart charge exp(−cK² L⁴) beats the exp(C L⁴+C L³log m)
envelope for K fixed sufficiently large, uniform on a compact source
interval. On the retained chart all scaled chords ≤C L⁷; actual
center/high-spin, Haar and quadratic errors are O(L²¹/sqrt(m)).
Weighted radial determinants and compact curl image determinants have
positive spectrum factors uniformly bounded above/below relative
to the undeformed quadratic norm; the free/periodic curl-image
codimension O(L³) costs O(1/L). For D_ij the all-even Fourier symbol
1−t(x_i+x_j)/Q is bounded away from zero, and its log Riemann-sum
error is O(log L/L) uniformly (first-derivative bound C/|k| off the
origin; split the zero cell). The true soft J differs from its nearest
center label by O((1−|τ|)) on the good chart; the anisotropic center
gas with precisely this orientation weighted q exp(t) has a uniformly
convergent small-activity expansion and O(1/L) boundary rate. In
particular its log derivative at zero is r(q) PER orientation, not
6r(q). With B use the genuine vertex determinant. Thus all three
limiting pressures have uniformly bounded second derivative near zero
and their indicated first derivatives, with per-site error bounded by
C[(log m)/L+L²¹/sqrt(m)]≤Cρ_m after subtracting the genuine signed
seed/long-clock denominator. No positivity of an arbitrary signed tilt
is needed for this upper. Since ε_m²/ρ_m→∞, exponential Markov at
t=±c₀ ε_m gives the whole-box absolute bad-set rate exp(−cV ε_m²).

## Homogeneous and mixed tile estimates, with no signed union bound

Threshold each tile into disjoint failure labels: first observable
violating its tolerance and its sign (fixed reflection-invariant tie
rule). If every tile has the SAME label on a rectangular b-compatible
torus, the corresponding global average differs from μ by at least
ε_m/2. Indeed B has no omitted site; each plane loses at most 2b ij
face starts out of b². The full b⁴ block has the same per-orientation
fraction ≤2/b. Each omitted measured face costs ≤m for energy and
≤1 for soft J; m/b=o(ε_m). Global concentration consequently bounds
the absolute value /Z of a homogeneous fully replicated label by
exp(−cV ε_m²). With V/v equal cells (v=b² or b⁴), the original
signed mixed chessboard gives ≤exp(−c v ε_m² k) for any k prescribed
labeled distinct cells. Bounded sharp indicators are admissible by
Borel approximation, as in the previous signed cluster cuts. Summing
over the fixed finite disjoint label pool costs only C^k.

For PLANAR cells at irregular even physical roundings first apply the
original mixed estimate in the two unused transverse directions
(grid of SINGLE sites; even in each direction). A label for one whole
transverse slice is simply the entire pattern of occupied ij tiles in
that plane. It is mirrored/repeated across N_perp transverse planes
with weight 1/N_perp. Exactly EMPTY slice patterns give factor 1.
For each occupied pattern use the genuine fractional ordered-slice
Hölder comparison of continuum-han-wilson-all-even.md successively
in i,j. Blank remainder strips contain no tests; every resulting
even-replica box has compatible b-grid in i,j, genuine Hermitian
clock and homogeneous tests in the other two directions. Each original
tile's normalized homogeneous test cost has total weight ONE after
both neighboring-exponent interpolations and the transverse root.
The vacuum interpolation cost after that root is ≤C b (n_i/n_j+
n_j/n_i) per occupied transverse slice, uniformly for b≪n_i,n_j;
this uses g(1)≤C·transverse-area on nearby physical boxes, not a
new transfer gap. The aspect bounds are fixed. There are at most k
occupied slice patterns for k marked cells, so the total seam cost is
O(b k), strictly dominated by c b² ε_m² k. This is why a separate
unpaid penalty per ALL physical planes, or coarse arbitrary-period
4-axis tiling without transverse replication, would be invalid.

Finally expand ∏(1−1_bad_i) EXACTLY before integrating. With N tiles,
 |Z_good/Z−1|≤(1+C exp[−c v ε_m²])^N−1.
Here log N≤log V=O(m), far smaller than v ε_m² even for the planar
tiles. This proves the stated full simultaneous removal from BOTH
true boxes. The sign-safe product expansion, defect cardinality and
sparse seam-cost budget are kernel checked in 060c938b. The key
model-dependent concentration and replica limits are analytic joins.
