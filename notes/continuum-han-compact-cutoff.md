[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual physical double ratio needs only compact Lorentz quadratures

Han, arXiv:2612.40411v1, §VI.4, Eq. 29; same original couplings and
A=3m+1 as continuum-box-readout.md and the mixed signed bound of
continuum-han-cluster-removal.md. At a site take the diameter D of its
eight physical frame points in H³ (one pinned, seven fully Haar
integrated). This does not depend on a choice of the pinned half-slot.
Cut off the actual model at **every** site, imposing

       D_v ≤ κ m,       κ > 3π²/11 ≈ 2.692 .

The domain of each of the seven SL(2,C) integrations is now compact:
in particular the seven rapidities relative to the pinned point are
bounded. At fixed physical sizes, on all even periods with
log L_i/m→3π²/11, the resulting compact-domain integral satisfies
Z_compact(C)/Z(C)→1 exponentially. Consequently the double ratio
computed with the same compact cut on C and 2C differs from the
ORIGINAL double ratio by a relative error going exponentially to zero.
No powers-of-two assumption, no probability interpretation of the
signed microscopic weight, no uniform a priori lower bound on R.

### The actual sharp rapidity threshold in the Haar envelope

Write k(u)=min(1,32/(1+u)), u=cosh r, and let the one-site star
envelope be P(X)=∏_{24 corners e}k(cosh r_e). These are the actual
shared relative rapidities of 8 Lorentz half slots forming K₂,₂,₂,₂,
with opposite-direction pairs 01,23,45,67. The key finite-dimensional
result, before applying any thermodynamic or large-cutoff limit, is

  ∫ P(X) exp(s D(X)) dH^7(X) < ∞   if and only if   s<4.

For s<0 this follows from ordinary integrability. For 0≤s<4 the tail
upper bound can be made explicit. For each distinct pair a,b set
θ=s/4, T=2θ+3(1−θ)=3−s/4>2. With the project's Haar normalization,

  ∫ P exp(s d(a,b)) dH^7 ≤ 64^24 [8π³/(T(T²−4))]^7,

and multiplying by 28 bounds the diameter moment, a maximum of 28
pair distances. A fixed rescaling of the Haar factors rescales the
prefactor accordingly. The original bulk limits use the same choice.

Here are the actual graph and analytic steps:
* r(g)=arcosh(||g||_F²/2)=2log||g||_op for g∈SL(2,C) because its
  singular values are λ and 1/λ. Thus d(a,b)=r(g_a⁻¹g_b) is
  left invariant, symmetric and obeys the triangle inequality.
* For EVERY distinct a,b the 24 undirected physical edges carry two
  edge-disjoint spanning trees plus four a→b paths, all mutually
  edge-disjoint. For opposite a=0,b=1 choose the paths through
  2,3,4,5. For adjacent a=0,b=2 choose the direct path and the
  three paths through 4,5,6. Explicit remaining trees in both cases
  are certified in HanSharpBoostTreePacking, together with the
  physical signed-axis permutations mapping to all other pairs.
  Independently, the same 24 edges admit THREE disjoint spanning
  trees (the three Hamiltonian paths).
* k(cosh r)≤64 exp(−r). Give the first packing weight θ, the
  second 1−θ. The four paths supply 4θ d(a,b) because each path
  length is at least the pair distance. The total weight of the
  trees is T, and the combined weighted length of every path and tree
  is at most the sum of the 24 original lengths. Hence
  P exp(s d)≤64^24 exp(−Σ_T w_T length(T)), where w_T≥0 sum to T.
  Weighted arithmetic–geometric mean bounds the last exponential
  by the mixture with weights w_T/T of exp(−T length(T)).
* For a tree, integrate successively from nonpinned leaves. Left
  Haar invariance gives (∫ exp(−T r(g))dg)^7 exactly. With true
  Haar radial density 4π³ sinh²r, the one-edge integral is
  4π³∫₀^∞ exp(−T r)sinh²r dr = 8π³/[T(T²−4)]. This accounts
  for shared angles and boosts rather than treating all physical
  corners as independent draws.
* Sharpness at s=4 is real for this one-star absolute majorant.
  Keep the other six nonpinned half-frames in any fixed small open
  precompact ball around the identity, and let the seventh escape
  to rapidity r. Exactly SIX factors are incident to it, each
  ≥exp(−r−O(1)), and the other 18 have a joint positive lower
  bound. D≥r using the pinned point. The remaining radial integral
  has a lower bound proportional to ∫ exp((s−6)r)sinh²r dr,
  divergent at and above s=4. This does NOT make κ critical for
  the actual signed theory.

### Why a one-site bound controls all physical boxes

Write Y_v=1_{D_v>R}, Z>0 the ORIGINAL face-normalized signed vacuum
and V the number of sites. The real one-site mark is defined
intrinsically using all eight slots; it survives every change of
pinned direction and reversal across a bond. By the full mixed
reflection estimate (now the tile is a SINGLE site), for every
subset A of k distinct sites,

 |I(∏_{v∈A}Y_v)| ≤ [M_s exp(−s R) Z^(−1/V)]^k,    M_s=∫P exp(sD).

Indeed, for the fully disseminated mark use the true site-factorized
upper envelope ∏_v P(X_v), not a presumed factorization of W.
The absolute all-site cost is ≤[M_s exp(−sR)]^V. Hard indicators
follow by continuous intrinsic cutoffs and dominated convergence
at fixed m,V; the upper bound for smooth approximations uses thresholds
approaching R from below as needed. For A empty the cost is one.
Exact finite inclusion–exclusion therefore gives

 | Z_compact/Z−1 | ≤ [1+M_s exp(−sR) Z^(−1/V)]^V−1.

Along physical scaling, log V/m→12π²/11 and −logZ/(mV)=o(1)
uniformly on the even tori. Choose s<4 close enough to 4 that
sκ>12π²/11. The right side is exponentially small in m for R=κ m.
This controls both original denominator and numerator on their own
physical scales, not just a formal counterterm. The same estimates
work uniformly for all greater R.

**Local insertions as well.** Fix one bounded |F|≤1 supported inside
a tile B of constant size. On even B-compatible grids the same
hard cutoff preserves its signed normalized expectation with an
exponentially small error, UNIFORMLY over F (hence local marginal
total-variation distance to the compactified signed model tends
to zero). To see this, mark a B-tile when any constituent site has
D>R. Its fully disseminated envelope costs at most
|B|M_s C^(|B|−1) exp(−sR) per tile, C=∫P. A tile carrying F alone
costs at most C^|B|, while F times the tile mark costs at most the
same as the mark. Genuine signed checkerboard dissemination applies
to the fixed set of labels 1, F, mark, F·mark, using mirrored copies
of F; the opposite side can always use the reflected coordinate
convention. Each costs an additional per-tile factor Z^(−1/N)
=exp(o(m)), N=V/|B|. Expanding only nonempty subsets as above gives
an exponentially small insertion error (one extra exp(o(m)) for F).
The original |I(F)| itself is at most exp(o(m)), also uniformly,
so normalizing by Z_compact instead of Z preserves the result.
Complex F follows by real and imaginary parts. Fixed local supports
are meant here, not arbitrary global bounded insertions.

**Boundary:** the sharp exponent permits a controlled *noncompact to
compact* reduction of the actual partition and its kept observables.
It is not yet a value or nonzero lower bound for the remaining compact
interacting double ratio, a UV uniqueness theorem, a global signed-law
total-variation bound, or a computationally economical quadrature.
Stock Lean HanSharpBoostTreePacking checks actual edge-disjoint trees,
paths, all signed slot relabelings and analytic budget algebra;
HanPhysicalRapidityVeto checks exact arbitrary-subset inclusion–
exclusion and error, and the polar integral's rational reduction.
The full analytic integration of the true model is not yet one
end-to-end kernel receipt.
