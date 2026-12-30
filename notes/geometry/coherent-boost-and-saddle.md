[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Stable, half-saturated and empty coherent SU(2) nodes

Work at a single kinematical node, with actual Haar probability P of SU(2)
on the tensor product of spin-j legs. A normalized spinor z_i means
the symmetric tensor z_i^{⊗m_i} at m_i=2j_i. Keep distinct rays with
positive multiplicity, combining coinciding ones. P is the orthogonal
Gauss projector; Z_m=||Pψ||², for the product ψ of these unit vectors.
This is not a gravitational evolution amplitude. Model-independent
algebraic identities below have stock Lean receipts; analytic arguments
are explicitly separated.

## I. Exact orbit law, before taking any limit

For g∈SL(2,C), let w_i=g z_i/||g z_i||. Then
 Pψ(z) = [∏_i ||g z_i||^{m_i}] Pψ(w).
This is a vector identity, including phase, when w_i are defined with
positive norm divisors rather than arbitrary projective sections. Apply
the polarized matching formula for every bra, using [g z,g z′]=[z,z′].
Decomposable bras span the full magnetic dual; symmetry of the groups
of m_i identical vectors realizes the actual spin-j_i spaces. Odd total
M=Σm_i projects to zero by the central element. The vector equality
therefore holds even at odd parity. For even M the stock Lean module
ComplexFrameProjection proves the determinant law in every magnetic
matrix element over any commutative ring (in particular C). Finite
normalizations of ALL measured geometric operators agree on equivalent
nonzero rays, not only products of dihedral averages.

## II. Strictly stable: a unique closed representative

Suppose every ray multiplicity is <M/2. Define, on positive Hermitian
2×2 H with det H=1, F(H)=Σ_i m_i log(z_i†H z_i). Every point has H=g†g;
geodesics through it have H(t)=g† exp(t e·σ) g, |e|=1. With the actual
Bloch unit normal ν_i=w_i†σw_i and x_i=e·ν_i, the exact increment of F
is Σ_i m_i log[(1+x_i)e^t/2+(1−x_i)e^{-t}/2]. Its first and second
derivatives at t=0 are Σm_i x_i and Σm_i(1−x_i²). If at least three
distinct rays occur, strict positivity holds in every nonzero tangent
direction (a Möbius transformation cannot merge points). Strict stability
implies at least three distinct rays. To see properness *uniformly* as
H escapes: use the eigen-axis of H, with eigenvalues e^t,e^{-t}, t≥0.
For distinct fixed rays choose disjoint small caps. At most one ray
lies within that distance of the contracting pole. Its summand is ≥−t;
all the others have summands ≥t+log c with c>0 independent of the axis.
Thus F(H)≥(M−2m_max)t−M|log c|. A minimum exists by compact sublevels,
is unique by strict geodesic convexity, and satisfies Σm_iν_i=0.
Write F*=F(H*), H*=g*†g*. F*≤0 by F(I)=0, with equality precisely
for already closed input normals. The balanced representative is unique
up to a common SU(2) rotation (and arbitrary gauge of spinor phases
if working only projectively). Its directions, not the original nonclosed
ones, control all measured shape limits.

## III. True normalized Haar integral: prefactor and closure window

For unit spinors write M_k=Σ m_i(k), ν_i(k)∈S², n(k)=Σm_i(k)ν_i(k),
B_k=k^{-1}Σm_i(k)(I−ν_i(k)ν_i(k)^T). Assume M_k/k bounded,
M_k even, n(k)/√k→d, B_k→B positive definite. The directions need not
be constant, and closure need not be exact at finite k. The actual
probability, not its integrand, then satisfies

 lim k^{3/2} Z_{m(k)}
   = (2π)^{3/2}/[π² √det B] · exp(−dᵀB⁻¹d/2).

Proof: write g=aI+i b·σ, a²+|b|²=1. The exact unit-spinor overlap is
a+i b·ν. The two hemispheres contribute equally since M_k is even
(g→−g); normalized combined density in b coordinates is
π^{-2}(1−|b|²)^{-1/2} d³b on |b|<1. For either hemisphere,
|a+i b·ν|²=1−[|b|²−(b·ν)²]. Hence the full product modulus is bounded
by exp(−k bᵀB_k b/2). Eventually B_k≥λI for a fixed λ>0.
For |b|≥1/2 the whole Haar contribution is ≤exp(−kλ/8) in modulus;
the apparently singular Jacobian at |b|=1 is integrable.
On |b|≤1/2 rescale b=t/√k. The rescaled integrand is dominated by a
constant times exp(−λ|t|²/2). At bounded fixed t its log expands to
i t·n(k)/√k − tᵀB_k t/2 + O(M_k |t|³/k^{3/2}), since
a=√(1−|t|²/k), and the finite number of directions is irrelevant for
the uniform one-factor remainder. The chart density tends to π^{-2}.
Dominated convergence and the real Gaussian Fourier integral give the
stated result including its normalization. If odd parity occurs infinitely
often, Z=0 on those k; a positive even-subsequence limit is NOT an
unconditional full-sequence limit.

Thus for a fixed strictly stable packet scaled m_i(k)=k m_i, on
even-total subsequences,
 Z_{km}(z) ~ exp(kF*) (2π)^{3/2}/[π² k^{3/2} √det B*],
 B*=Σm_i(I−ν_i*ν_i*ᵀ), ν_i* the balanced directions. Both the exponential
rate and the stable prefactor depend on physical data; for a closed
nondegenerate packet the rate vanishes. The strict hypotheses matter:
one cannot extend the positive-definite determinant formula to collinear
data. Nor is this a claim uniform over shapes approaching B singular.

## IV. Half-saturated: exact finite-color alternative

If exactly h=M/2 constituent slots have the same ray u, group them
together (an actual permutation of like tensor slots, with the same
permutation on every bra). Write the other h unit spinors v_s; they need
not coincide. In any surviving singlet matching all h u's must pair
across the cut, using *each* v_s once. Thus for arbitrary polarized
bras the full projected vector is the reference Pψ(N^h,S^h) (N,S
orthonormal north/south basis) multiplied by ∏_s[u,v_s].
This holds for general common u as stated, with determinant signs
relative to [N,S]=+1. Distinct surviving matchings affect only
the reference vector. Its norm²=1/(h+1), the squared overlap with
the unique spin-h/2 ⊗ spin-h/2 singlet on the two maximal-spin
blocks. Equivalently count h! cross matchings and divide by (h+1)!.
At spin dilation k the probability is *exactly*
 (∏_s |[u,v_s]|²)^k/(kh+1).
This includes genuinely many-ray semistable inputs, not just two rays.
One conflicting copy of u in the nominal second block makes Z=0; this
is the >half unstable case. With nonzero Z the *whole output ray*
is independent of all remaining directions for this fixed partition.
The unit-input exponential rate vanishes only if every v_s is antipodal
to u; all other nonzero cases decay exponentially with prefactor k^{-1},
rather than the interior k^{-3/2}. The rank-one output ray is not an
extra spacetime degree of freedom. Algebraic theorem: SaturatedHaarRay.

Scope: exact finite-spin GL determinant covariance, stable versus boundary
mechanism and exact boundary ray collapse use the actual projector. Smooth
convexity, global minimizer, Haar DOM/convergence and Fourier Gaussian are
proved analytically here; **not all these analytic steps have Lean receipts**.
