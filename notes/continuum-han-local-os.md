[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Single-patch defects in the actual SIGNED Han ensemble

Target: Han [arXiv:2612.40411v1](https://arxiv.org/abs/2612.40411), Eqs.
(1)–(3), and the physical growing tori of §VI.4. Use the original
gauge-fixed seven noncompact Lorentz half-frames/site, A=3m+1, t in
the previously established narrow fugacity band with η(t)≠0, λ=t³/4,
fixed real Immirzi parameter. Each even-period signed partition Z is
strictly positive for sufficiently large m. All observables below are
normalized by THIS signed partition, not by the absolute integral.
All four periods may grow at arbitrary rates, including the physical
exponential length scale; they need not be powers of two.

**Result.** Let B be a fixed rectangular block of sites in lattice
units. Suppose a bounded continuous local insertion |F|≤1 on B can
be nonzero only when at least J distinct complete plaquettes inside B
have |Re τ₁|/4 ≤ c<1 (equivalently the project's normalized
fundamental four-corner row has modulus ≤c; use that row definition
if conventions for τ differ). J≥1; the locations need not be fixed.
For **every** r in (max(c,50/51),1), for all sufficiently large m,

              | <F>_signed |  ≤  r^(J m),

uniformly in all even rectangular periods containing the block and
in the choice of F. A tag in a fixed physical growing box therefore
has exponential suppression for the true *signed marginal*, not just
zero density in the absolute ensemble. The exact supremum over
bounded tests gives the same limsup exponent for the total variation
of the PUSHFORWARD signed measure on the local bad set. This is
different from the pushforward of the full total-variation measure.
No assumption that the microscopic density is nonnegative.

### Reflection and actual local geometry

Write the normalized real signed functional as I. For a real bounded
half-observable f, OS from the true cyclic Lorentz seam gives
I((f−x)(θf−x))≥0 for all real constants x. The true weight is
pointwise real and invariant under layer exchange/conjugation, hence
I(θf)=I(f). At x=I(f) this gives

                  |I(f)|² ≤ I(f θf).

This step never substitutes |W| for W. Four-direction reflection
is allowed, not just one chosen Euclidean thermal clock: rotate the
true pinned half-edge from any direction into the time slot, repin
all eight half-frames at that site and use the already verified
sevenfold Haar change of variables. Site translation costs no factor.
A bond reflection flips inward/outward half slots in the reflected
axis; for any marked square its reversed traversal consists of the
same four spin matrices in transposed-adjoint order up to a cyclic
permutation. The real trace is unchanged. The half observable may
depend on arbitrary site variables, not just radial ones: the repin
is a continuous site-local transformation and keeps the transformed
test bounded. The imaginary tests follow from pointwise reality of
the measure by taking the real part after a constant phase rotation.
Underlying leaves: HanEvenReflectionPositivity, HanSpacetimeRotation,
HanNoncompactReanchoring, HanOrderedSquare, HanPointwiseReality.

If the present occupied slab has width w and 2w≤L along that axis,
choose the reflection bond at its right end. It is supported in a
single half-torus; the opposite seam causes no overlap. In translated
coordinates its reflected sites are 2w−1−x. These occupy the adjacent
empty interval [w,2w), including the correct shift of the base of a
reversed link. This doubles the copies with disjoint complete marks.
Continue along all four axes, doubling only while the old support fits
in a half-torus. For periods L_i and patch widths b_i≥1 put

   k_i=floor(log₂(floor(L_i/b_i))), M=2^(Σ k_i), |B|=Π b_i, V=Π L_i.

Then M |B|≤V≤16 M |B|, on EVERY admissible even box. A non-dyadic
box leaves some sites blank, which is harmless. With P the product of
the M reflected local insertions (|P|≤1), iteration gives
|I(F)|^M≤I(P). Nonzero P forces at least J M distinct marked faces.
Thus one normalized *signed* expectation has been turned into an
extensive mark constraint without assuming any statistical independence.

### Sharp exponential base inherited from the true stack

Let q=max(c,50/51); 50/51 is the present occupation-tail bound, not
a measured physical critical coupling. The retained-face estimate
HanMeasuredDefectDensity.marked_density bounds the absolute integrand
on configurations where P≠0 by (2 momentBound q^m)^(JM) times the
normalizable true seven-frame Haar envelope (choose any JM of the
distinct marks). Its integrated cost is (oneCap)^V. Therefore

   |I(F)|^M ≤ (2 momentBound q^m)^(JM) (oneCap)^V / Z.

After log and division by M (the zero insertion is trivial),
the per-cut cost from the majorant is ≤16 |B| |log oneCap|. The signed
bulk bound gives |log Z|≤ε m V on ALL such boxes, eventually for
each ε>0, in face-normalized conventions. Consequently

   limsup_m (1/m) log sup_{boxes,F}|I(F)| ≤ J log q.

This is stronger than the preceding density and two-/three-clock
statements: a single local signed defect or a prescribed local
multi-defect survives with exponentially small local weight. No lower
bound or independence is claimed. To pass from continuous tests to
the local variation on the closed bad set, enlarge c to c'>c, use
regularity of finite signed Borel measures on the finite-dimensional
local frame product, and test on the open set with the enlarged bound.
Then send c' down to c. No global signed-probability interpretation.

**Boundaries.** The result does not show that the normalized signed
marginal is positive on the good set, or that the full absolute and
signed ensembles are close in total variation. It does not show
that defects occur nowhere in an exponentially large physical box,
nor that a macroscopic Wilson loop tends to its center, nor
noncollapse/uniqueness of the absolute pressure remainder R(2C).

Fresh pinned Lean core: bond reflection, reversed edge and finite
non-dyadic four-dimensional packing 72787590; OS amplification and
sharp per-patch log budget 94e69328. The actual one-cut Haar/OS
real-integral join is in HanSignedLocalReflection (Mathlib source).
The entire spatial transport/growing-volume assembly above is an
analytic argument using the indicated previously developed Han leaves,
not a fully kernel-checked current bridge.
