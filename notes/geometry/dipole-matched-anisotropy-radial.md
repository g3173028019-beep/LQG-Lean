[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All angular sectors of the actual matched, area-changing two-vertex dynamics

This is the U(N)-invariant TWO-VERTEX Hamiltonian on the entire face-matched two-node graph, not the graph-changing Hamiltonian of full gravity and not a truncation to its one-dimensional homogeneous intertwiner per area. Published starting operators, commutators and conventions: Borja–Díaz-Polo–Garay–Livine (2010), https://arxiv.org/pdf/1006.2451 Eqs.(13),(24),(50),(52)-(54),(63),(83). Finite U(N) representation: Freidel–Livine https://arxiv.org/abs/0911.3553. The multiplicity-free finite fuzzy Grassmannian decomposition and Casimir values are known mathematical input, e.g. https://arxiv.org/pdf/1204.3347 Eqs.(28),(33),(36). What follows is their application to the actual graph's matched Hilbert space, including the radial transitions, zero-weight angular multiplicities and their physical readouts. No literature-priority claim.

Keep N>=4. Set E=sum E_ii=2J, J the total spin per vertex. Let e and f be respectively the total matched E_ij E_ij and F_ij F_ij sums from Eq.(50), and tilde e=e+2(E+N-1). At fixed J the whole matched space is the zero weight of End(H_J), H_J the rectangular U(N) irrep (J,J). Write C(J)=2J(J+N-2). On this space
    e=C(J)-L,    L=(1/2)sum ad(E_ij)ad(E_ji).
The rectangle times its dual contains exactly one copy of every irrep with highest weight
    (p,q,0,...,0,-q,-p),    0<=q<=p<=J,
where for N=4 the two middle q,-q entries are adjacent. Each has zero weight: the listed dominant integral highest weights lie in the root lattice (also immediate from the type-A zero-weight semistandard tableaux). The matched multiplicity is its zero-weight multiplicity, NOT its whole group dimension. L on this irrep equals
    c(p,q)=p(p+N-1)+q(q+N-3).
This follows directly from (1/2)sum_i lambda_i(lambda_i+N+1-2i). The whole homogeneous sector used as the paper's principal example is p=q=0.

Since f,f† commute with the full global U(N), they act radially by scalar intertwiners between these copies, preserving each zero-weight polarization mu in a consistent unitary identification. The first occurrence is J=p, hence f must annihilate it. Write a_J for HALF the lowering amplitude. From [f,f†]=4(E+N) tilde e on the equal-total-area space, it obeys
    a_(J+1)^2-a_J^2=(2J+N)[2(J+1)(J+N-1)-c(p,q)],  a_p=0 .
The exact factorization of its unique solution:
    a_J^2=(J-p)(J+p+N-1)(J-q+1)(J+q+N-2).
It is positive for J>p. This constructs the compatible phases of all identifications rather than presuming a free multiplicity state can be chosen independently at each area. DipoleAngularRadial.oscillator checks the finite difference as a polynomial identity. For p=q=0 the physical amplitude 2a_J reduces to the paper's Eq.(63).

Use now the factor-two-rescaled Hamiltonian convention of that paper's Eq.(83): H=(lambda tilde e+sigma f+conjugate(sigma) f†)/2, with phases of sigma removable by a radial gauge. Its complete reduction on the algebraic domain is a direct sum, one per (p,q,mu), of scalar Jacobi matrices on J=p,p+1,...:
    diagonal lambda d_J,      d_J=(J+1)(J+N-1)-c(p,q)/2,
    off-diagonals |sigma| a_J and |sigma| a_(J+1).
Every individual link spin is matched between the two nodes, but J is not conserved when sigma is nonzero; this is a genuine area transition, not an expectation-value potential. Global labels p,q and their polarizations do survive. At fixed J and sigma=0 the spectrum of e follows immediately. Its angular frequencies have gcd gcd(N,2) for J>=1: the p=1,q=0 and p=q=1 gaps are N and 2(N-1), while every allowed gap is even for even N. Thus the original e has common projective revival 2pi/gcd(N,2), unlike a generic arbitrary nearest-color walk.

Some explicit genuine matched angular preparations: at J=1 one can label the orthonormal states by a pair {i,j} of distinct spin-1/2 links; both nodes are paired into the unique singlet. Constant amplitudes are the homogeneous component. Amplitudes h_i+h_j for sum h_i=0 span an N-1 dimensional p=1,q=0 zero-weight component; the other amplitudes of zero pair-incidence row sums span p=q=1, dimension N(N-3)/2. This follows either by direct application of E_ij or by the Johnson-graph decomposition: e acts on diagonal pair occupations as the Johnson adjacency plus 2I, and its three eigenvalues agree with C(1)-c. For instance |12>+|34>-|13>-|24> lies in the last sector. Repeated f† carries these actual shapes out to arbitrarily large total J with the above amplitudes. These matched boundary data retain more information than an isotropic area label.

When lambda>2g, g=|sigma|, each radial Jacobi operator is essentially self-adjoint (at infinity diagonal lambda J^2 dominates the off-diagonal relative bound 2g J^2, or by the nonunit roots of the leading recurrence). The whole matched Friedrichs operator actually has compact resolvent, not just each channel. The matching critical operator with lambda=2g is >=g/4 by the adjacent spectral note; adding (lambda-2g)d_J gives the coercive lower bound
    H >= g/4 + (lambda-2g)(2J+N-1).
Here d_J>=2J+N-1 holds uniformly in p,q<=J: the remainder doubled is (J-p)(J+p+N-1)+(J-q)(J+q+N-3). Each fixed J level has finite dimension; compactness follows by form-domain tails. Per-channel finite-support cores give essential self-adjointness also on their algebraic direct sum. No assertion of explicit finite weak-coupling energy levels.

The unshifted e and the physical shifted tilde e differ by a nonconstant amount when J changes. Omitting this shift or the factor two would give the wrong critical threshold. The following note solves this precise radial Hamiltonian at and across criticality.
