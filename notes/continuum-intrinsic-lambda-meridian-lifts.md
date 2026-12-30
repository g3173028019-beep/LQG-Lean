[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complementary cosmological spins are not 70 independent choices: a finite-level three-face response

In the improved Han–Pan model there is information in the native face sum that disappears if every area is replaced by one real number. Even with the entire external marking fixed, the colored 31-cell ball admits **2^25 distinct compatible internal meridian-sign patterns**, not 2^70. The standard face-dimension factors do not cancel merely because the complementary label has a negative q-dimension: on this ball their sign always multiplies to +1. Nevertheless the magnitudes correlate three faces in a way that no product of independent face averages reproduces. This is an exact finite-level fact about the meridian/face factors, not a computation of the full Chern–Simons partition function.

## One geometry, two internal area labels

[Han–Pan, equations (55),(56),(79)](https://arxiv.org/html/2504.06427v2) takes k=8N, j=0,2,...,4N−2. For non-endpoint 0<j<k/4 on the low branch the complement j'=k/2−j is another allowed even spin with exactly the same physical area: both give |Λ|A/3=4πj/k under the two branches of (56). For SU(2) puncture data, a meridian O on the first conjugacy class has eigenvalues exp(±2πij/k); −O belongs to the complementary conjugacy class. They have the same projective Lorentz holonomy, not the same trace or same framed eigenvector. In the spinor/Fock–Goncharov description an eigenflag may have to be exchanged: [Pan, sections III–V and Appendix B](https://arxiv.org/html/2504.06428v1). Do not merely change a label while holding this framed representative fixed.

Starting with a compatible set of tetrahedral meridian holonomies, replace O_f by (−1)^β_f O_f (likewise on its conjugate/inverse occurrence) and hold every boundary sign fixed. Group-valued tetrahedral closure is preserved exactly when each tetrahedron has an even number of flipped faces: central factors commute through its actual ordered holonomy product. This is a statement about the SL(2) lift of the same projected face transports. A compatible flip can always be effected by signing transports along primal edges as below. It does not follow that it is a distinct smooth spin structure, or that the original Chern–Simons phases/longitude framings agree.

## Count on the actual colored ball

There are 5 internal vertices, 30 internal edges, 70 internal triangles and 75 internal tetrahedra. Let δ be the relative simplicial coboundary over F_2. The signs are β∈ker(δ:C²→C³), since the boundary is fixed. For (D⁴,S³), H²_rel=H¹_rel=0 and H⁰_rel=0. Hence every compatible sign is β=δa for signs on actual internal edges, and the dimension is 30−5=25; the five internal-vertex sign changes account for the redundancy. Equivalently direct incidence gives rank δ¹=25, rank δ²=45, and δ²δ¹=0. No triangulation-independent count is being asserted: these numbers pertain to the unchanged-boundary 31-cell construction. The note's Python computes from the two vertices of each of five colors; Lean checks the physical location of all masks, both ranks and the two-step closure.

This description also lifts the projected tetrahedral meridians concretely: multiply an old spin transport on a primal edge by the assigned central sign. The product around each oriented triangle changes by (−1)^β_f; reverse edge transport is still the inverse and the marked exterior is untouched. Matching the actual gluing-coordinate phases and all longitudinal/FN twists for the full quantum amplitude is **not** proved merely by this cellular argument.

## The actual face weights, including the sign

Take the permitted face exponent p=1. With [n]_q=sin(2πn/k)/sin(2π/k), let θ_f=4πj_f/k, η=2π/k. Then
 [2j'_f+1]_q = −[2j_f−1]_q,
 r_f := |[2j'_f+1]_q/[2j_f+1]_q| = sin(θ_f−η)/sin(θ_f+η)>0 .
Every internal edge has exactly six incident triangles, all internal: after its two colored vertices are fixed, there are three free colors and two choices per color. Flipping any edge therefore toggles an *even* number of faces. Every relative meridian cocycle is a sum of such edge stars and has even Hamming weight. Thus all 2^25 **products of face factors** have the same sign, exactly at finite k; this argument works for all integer p. It cannot preclude cancellations from the separate vertex and edge amplitudes, and it does not assume that every admissible area tuple defines a common exact finite-k metric.

For k=16r and all marked reference spins j=k/8=2r, the ratio r_f is exactly one, because θ_f=π/2. Consequently the lift sum of the genuine face *factor alone* is exactly 2^25 times its single-sheet value, without invoking a continuum or saddle approximation.

## The first local correlation and an exact source test

Under uniform averaging over the finite set of compatible relative lifts, every individual face bit is fair and every pair of distinct face bits is independent. Their 70 edge-incidence row vectors are nonzero and pairwise distinct. The first nontrivial constraint involving a minimal number of faces is a triple: three faces that cone an old boundary triangle to an inner vertex. A tetrahedron with one inner and three outer vertices gives β_f⊕β_g⊕β_h=0. There are exactly twenty such triples. To see exhaustiveness, a row of a one-inner triangle has two internal edges; the other types have three. Three two-edge rows cancel only if they are the three spoke-pairs of one inner vertex on the old three-point boundary triangle. If two rows each contain three edges and the third has two, the first two would have to share two edges, which distinct triangles cannot. The other numbers of odd rows cannot cancel. The finite incidence check independently counts 60 unordered pairs whose XOR is another row, or 20 unordered triples.

Choose three face ratios a,b,c on one such cap, with all other ratios equal to one. The normalized compatible lift sum, after dividing by the reference face factor, is exactly (1+ab+ac+bc)/4; the independent-bit rule erroneously gives (1+a)(1+b)(1+c)/8. The difference is
 (1−a)(1−b)(1−c)/8.
For instance k=32 allows the neutral j=4 on the other faces, and j=2 on the selected three yields a=b=c=sin(3π/16)/sin(5π/16), strictly between zero and one. The discrepancy is strictly nonzero. These are genuine finite-level face labels/weights, not a claim this selected assignment is a full Lorentzian four-simplex critical point.

In general put t_f=−log r_f. Uniform lift averaging yields the exact expansion
 E[exp(−Σβ_f t_f)]=[∏_f e^(−t_f/2) cosh(t_f/2)] Σ_(relative 2-cycles U) ∏_(f∈U)tanh(t_f/2).
Averaging the characters of δa kills every U with a nonzero internal-edge boundary; the empty cycle contributes one. The smallest nonempty U's are precisely the twenty caps. Thus relative to independent face averaging, the first connected contributions are products of three tanh(t/2)'s. If the scaled reference areas stay in a compact subset of 0<θ<π, t=4π cot(θ)/k+O(k^−3); the generic discrepancy starts at order k^−3, while it vanishes for perfectly neutral faces. This analysis does not promote the isolated face factor to a probability of a whole quantum geometry. It identifies exactly what an eventual full calculation has to retain before drawing any conclusion about spin-sheet interference.
