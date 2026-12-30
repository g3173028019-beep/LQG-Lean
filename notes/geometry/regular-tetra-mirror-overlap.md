[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Can one distinguish the two handed regular quantum tetrahedra?

**Answer.** At a labelled four-valent SU(2) node put equal spins j=k/2
and take the two normalized Livine–Speziale coherent intertwiners for
mirror regular tetrahedra. For every k≥0 their overlap *in magnitude* is

    0,                                     if k=1 or 2 (mod 3);
    (4m)! / [(2m)!(m!)² T_(3m)],          if k=3m,

where T_k = Σ_(a+b+c=k) [k!/(a!b!c!)]². In particular j=1/2 and j=1
give perfectly distinguishable states, while j=3/2 gives 4/31, not
zero. On the surviving subsequence the amplitude is
√(8/3) (4/9)^k [1+O(1/k)]. This is not a transition rate under a
Hamiltonian. The edges carry labels: quotienting by all permutations
as an *additional* gauge condition would change the question. Global
phases of normalized spinor sections are not observed.

Coherent projector and Hilbert-space conventions are the usual group
average, e.g. [Barrett et al, §3.1–3.2](https://arxiv.org/abs/0902.1170)
and [Freidel–Krasnov–Livine](https://arxiv.org/abs/0905.3627). The
specific evaluation below is independently derived; no priority claim.

## 1. Physical projection and the exact selection rule

Choose ω=exp(2πi/3). Use homogeneous spinors z_0=(1,0) and
z_1,z_2,z_3=(1,t),(1,tω),(1,tω²), t=√2. After restoring the
individual unit norms the pole has unit height and the other three
directions have height −1/3, pairwise cosine −1/3, hence exactly
close. Complex conjugation reflects the y axis and reverses the signed
triple without moving any label. The magnetic Haar projector P is
real, self-adjoint and idempotent. Consequently its two diagonal
norms agree; the crossed Hermitian overlap has two *unconjugated*
copies of the same spinors in its bilinear contraction. Individual
spinor normalizations and the common projector factorial cancel.

A 120° rotation about the pole cycles the three base face normals.
Equivalently replace each spinor's lower component by ω times itself;
all two-spinor determinants acquire ω. For the crossed amplitude,
each bond carries two determinants. There are 2k bonds and a common
cyclic relabelling permutes the 4k slots, preserving P. Thus
H = ω^(4k) H = ω^k H, which forces H=0 unless 3 divides k. This is
a selection rule of finite labelled polyhedral shape space, not an
asymptotic cancellation. TetraChiralSelection.mirrored_zero derives it
against the actual magnetic sum. The argument in fact works for any
complex t in the raw affine chart; t=√2 gives the regular *closed*
representative.

## 2. Actual many-slot projector, not a recoupling ansatz

Write [ij] for the determinant. The general exact site kernel is the
sum over labelled perfect matchings of product of [ij]_bra[ij]_ket,
divided by the common (2k+1)!. Same-leg bonds vanish. With k slots
per leg, the six edge multiplicities are forced into opposite pairs:
n01=n23=a, n02=n13=b, n03=n12=c, a+b+c=k. There are exactly
(k!)⁴/(a!b!c!)² labelled matchings of this type: choose which slots
go to each of their three partners at all four legs, then pair the
selected slots along each of the six edge types.

Set U=[01][23], V=[02][13], W=[03][12]. Here
U=t²(ω²−ω), V=−ω²U, W=ωU. In the magnetic self norm all three
squares are |U|², while in the mirror amplitude the squares are
U²(1,ω,ω²). Hence the magnitude is |A_k|/T_k, where

    A_k = Σ_[a+b+c=k] [k!/(a!b!c!)]² ω^(b+2c).

This uses *all* matchings, no chosen saddle or intertwiner subset.

## 3. Evaluate the surviving subsequence

Let f(z)=Σ_(r≥0) z^r/(r!)², D=z ∂z. The coefficient of z^n in
H=f(z) f(ωz) f(ω²z) is h_n=A_n/(n!)². Since D² f(λz)=λz f(λz),
the product obeys the following formal differential equation:

    D^4 (D−1)^2 (D−2)^2 H = 4 z³ (4D+3)(4D+9) H.

Short certificate: make the eight products F_S in which D acts once
on each factor indexed by S⊂{0,1,2}. Leibniz gives
D F_S=Σ_(j∉S) F_(S+j) + z Σ_(j∈S) ω^j F_(S−j).
Reducing both sides to that basis, in mask order 0,…,7, gives the
same row z³(108,192,192,128,192,128,128,0). This proof works
in formal power series; no convergence or asymptotics is needed
here. The differential elimination and actual product jet have
independent stock-Lean certificates in TetraBesselClosure.

Thus for n≥3:

    n⁴(n−1)²(n−2)² h_n = 4(4n−9)(4n−3) h_(n−3).

Together with h_0=1, h_1=h_2=0 from the cubic phase, this fixes every
coefficient. For k=3m substitution gives

    h_(3m)=(4m)! / [(m!)²(2m)!((3m)!)²],

by successive factorial cancellation; it is strictly positive.
No equivalent of the zero selection rule persists on multiples of
3. For example A_3=12, T_3=93.

## 4. Sharp large-spin distinction and the physical measurement

T_k is 9^k times the probability that two independent three-category
multinomials (k draws, 1/3 each) coincide. On the first two counts
the difference is a zero-mean aperiodic walk with one-step covariance
2[[2/9,−1/9],[−1/9,2/9]]. In its Fourier inversion integral
|1+e^{ix}+e^{iy}|^(2k)/9^k, only the origin of the two-dimensional torus
attains the maximum; Taylor expansion there is even with positive
quadratic term and bounded fourth remainder, and outside a fixed
neighborhood the modulus is exponentially smaller. Laplace's
integral gives T_k = [3√3/(4πk)] 9^k [1+O(1/k)]. Stirling similarly
gives A_(3m)=64^m/(√2 πm)[1+O(1/m)]. Their ratio produces the
stated sharp prefactor, not just an upper bound. A readout projecting
on a known one of the two shapes has false acceptance |A_k/T_k|²,
zero on two residue classes; if equal priors and optimal single-copy
discrimination are assumed, the error is (1−sqrt(1−|A_k/T_k|²))/2.
No inference about a propagating tetrahedron or parity violation.

Scope: kernel-level direct magnetic zero selection theorem; separate
algebraic Euler-operator/three-factor certificates. The full matching
multiplicity assembly, finite nonzero closed form and asymptotic
evaluation are analytic proofs here, not advertised as a single
end-to-end Lean theorem. Only exactly regular, equally weighted
*labelled* tetrahedra, not arbitrary pairs of polyhedra.
