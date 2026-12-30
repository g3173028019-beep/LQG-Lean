[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-area original Wilson: positive odd caps and zero *lattice* area rate

Combine the microscopic center law with a NEW matrix-valued use of
the actual signed OS seam. In the same physical Han boxes, for the
normalized trace of the genuine compressed spin-j cyclic wedge
product (fixed half-integer j), on any macroscopic rectangle of ODD
lattice side lengths k,w, strictly inside the torus,
  W_m(k,w)>0,        -log W_m(k,w)/(k w) -> 0 .
At the same time W_m(k,w)<=C exp[-c(k+w)]. In particular this
actual observable does not vanish by an exact sign cancellation or
by a nonzero area tension in CUTOFF units. The denominator here is
the number of lattice faces: it is not the physical area a_m² k w.
Neither a renormalized physical string tension nor a perimeter-only
asymptotic equivalent is deduced. The previous upper alone did not
give positivity or prevent exp(-c k w). For the ordinary compact
polar Wilson path the same lower proof applies to coordinate planes
for which the two reflections leave the chosen raw pin unchanged
(in particular any plane in the other three axes); the compressed
path is independent of that choice and the assertion holds in all
orientations. No lower for rectangles with an even number of edges
in either direction is asserted here.

## The original path fits a positive physical seam

Choose a bond-reflection plane normal to x. Mark on it two edge
midpoints separated by w along y. On one side choose a U-shaped
open path with depth i, first/last points on these mid-edges. The
matrix A_i is a product of actual site wedges along this open cap
(including the wedges at its vertical far side), not its trace.
In raw variables at a visited site it is the compression
Phi_j(g_(in)^(-1) g_(out)). Reflect and traverse the open path in
reverse: each wedge becomes its Hermitian adjoint, exactly, since
g_in^(-1)g_out reverses and the actual unitary Lorentz representation
is orthogonally compressed. Reanchoring all eight slots on reflection
cancels from every ratio g_in^(-1)g_out. The endpoint color indices
live on the two common mid-edges, so no extra missing cross-seam
matrix must be inserted. Consequently tr(A_i (theta A_l)^*)/d
is the entire original rectangle of longitudinal width i+l+1,
the extra one being the two half-edges. In a lattice orientation
where the raw pin is left alone, K_in^(-1)K_out for the bare compact
polar wedge behaves identically by permutation of slots and adjoint.
Do not assume individual polar rotations reanchor in that simple
way in the other orientations.

For arbitrary coefficients a_i apply genuine nonnegative_OS to each
entry of sum a_i A_i and sum the d² squared seam forms divided by d.
Thus [W_m(i+l+1,w)]_(i,l) is positive semidefinite on all allowed
depths 0<=i,l<n_x/2. The other physical seam is outside these caps.
Opposite x positions just translate the same contour. The identical
statement with x,y interchanged holds. In particular u_n=W_m(2n+1,w)
is nonnegative and u_n²<=u_(n-1)u_(n+1) whenever those cap depths
fit. If an interior u_b>0 this inequality forces its neighbors and
then the entire odd-index range to be strictly positive. On positive
terms n -> log u_n is convex. This is not a positivity assertion for
every nonlocal insertion of the original signed weight.

## Long central loops provide finite seeds; do not exchange limits

Let b>=1 be any FIXED integer chosen before sending the cutoff m
to infinity. On each of the few fixed seed rectangles of sides 1 or
2b+1, all boosts shrink and the compact tree recovers its unique
genuine signed center/Haar limit. The compressed loop therefore has
the same finite limiting trace as the Z2 Wilson loop. There is a
constant A(q) independent of b giving
  W_Z2(2b+1,2b+1)>=exp[-A(q)(b+1)]>0.
Only a perimeter lower, not a claimed particular low-activity
coefficient, is needed. For a primary cross-check see
[Forsström–Viklund, arXiv:2304.08286v2, Thm. 1.2](https://arxiv.org/html/2304.08286v2):
their q=e^(-4 beta) at dimension four, and q<1/50000 puts beta>beta0
in (1.1). No disputed subleading coefficient is used. Alternatively
the same anchored small-q sheet expansion from the center note
proves the bound directly: inserting a loop multiplies each negative
sheet by its intersection sign with a spanning 2-chain. A finite
closed sheet with n faces fits a padded box of diameter O(n); it has
a 1-cochain primitive supported in that box, since the relative H²
of a 4-box vanishes. By discrete Stokes its intersection sign can be
negative only within O(n) of the contour. A connected cluster of
total size n with a nontrivial sign likewise has a member near the
contour; its candidates for an anchored face are O(P n⁴). Absolute
cluster sums at strictly larger small activity than q give an
exponentially summable size tail. The real log of the normalized
Wilson lies within C(q)P of zero by summing these terms. This also
shows its elementary finite positive value, independent of a claim
about a putative error or correction to the original Han paper.

It follows for all sufficiently large m (threshold can depend on b)
that log W_m(2b+1,2b+1)>=-A'(b+1), while W_m(1,2b+1)<=2.
The same fixed widths 1,3 give strictly positive seeds for other
needed caps. Uniformly for arbitrarily LONG k the one-lattice-cell
strip bound also gives W_m(k,1)<=2: the proof in the strip note
used only boundedness and odd parity on its k collinear internal
edges, hence applies to the measured compressed trace as well.
For example W_m(2n+1,1)>0 for all n by the finite 1x3 seed and
the cap Gram inequality. The positive (2b+1)² seed similarly
propagates positivity along x at width 2b+1, then along y for each
such x. These steps justify every logarithm below.

Set f(n,v)=log W_m(2n+1,2v+1). For n>=b, convexity gives
 f(n,b)>= (n/b) f(b,b)+(1-n/b)f(0,b)>=-C(q)(n+1).
Apply convexity in the second axis for v>=b, with
f(n,0)<=log 2, to get
 f(n,v)>=-(C'(q)/b)(n+1)v .
For two diverging physical sides take the limsup of minus the log
divided by the lattice area, then send the fixed b to infinity. The
matching liminf bound zero follows from the established perimeter
upper (or any uniform upper). No source needs to be controlled on
a growing square BEFORE taking this limit. Right up to the physical
scale this separates the perimeter cost, possible physical finite
area dynamics, and the wrong assertion of a positive fixed-cutoff-
units area coefficient.

Core HanWilsonOpenCap c2d854d8 checks physical midpoint gluing widths
and signed convex extrapolation. The matrix OS, UV center, cluster
bound and macroscopic limit here form an analytic join, not one
complete kernel-verified controlling theorem.
