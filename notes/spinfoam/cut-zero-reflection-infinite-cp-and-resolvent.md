[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact cut-zero reflection sewing and infinite-dimensional physical positive transfer

This gives a POSITIVE gluing condition for the original actual link, in contrast to the earlier strict twisted/mirror difference. If the six true seam slice colors on BOTH end caps are zero, the ordinary full-spin transfer is EXACTLY independent of the half-turn in sewing the two genuine disks, under their natural half-cap Hilbert identification. Equatorial h are complement-reflected, which includes the full true separated growing-h area patch. This result does not require matching or reflecting the other cap slice colors, nor a fixed finite set of shape tags. It includes ALL arbitrarily large internal slice colors of both halves and all their true normalized cap tags. Under Hilbert-Schmidt vectorization the actual cut-zero compression is a compact, self-adjoint completely positive map with a positive Perron eigenoperator. We also give an explicit cut-zero positive polynomial full-spectrum comparison for growing separated h, and an exact positive Schur correction from this measured sector to the genuinely unmarked full transfer.

This is a real restricted gluing consistency and positive refinement statement, not unconditional positivity of full T. The equality is between two genuine disk sewing operations on their naturally identified cut-zero cap spaces, not on all exterior triangulations. In repeated measured refinements the cut-zero condition is imposed at intermediate slices; other internal colors and shapes are unobserved. Separately the full unmarked two-band return and resummed all-depth resolvent obey a positive excess over the cut-zero response. We explicitly distinguish these two operations. No claim of full continuum propagation, a sharp relative pressure, or negative/positive top gap uniformly in h is made.

## 1. Exact physical condition making the actual seam twist trivial

Use the actual 12-cell disk R and six-edge cut C of full-twisted-half-band-sewing.md, with boundary hexagon (1,11,2,14,4,13). On every cut slice edge set both m_e=n_e=0. Other slice spin labels in either half are arbitrary physical colors, with NO requirement that their values agree under complement. For each cut edge the actual side tetra has only its two radial spins left. Its SU2 Gauss law forces them equal and its invariant is the unique normalized bivalent cup. The six cut edges form one connected cycle, so ALL SIX shared radial face labels are a common j. Interior longitudinal labels in either disk are not constrained here to j: every physically admissible internal color still contributes. The six cup tags are unique. Thus the entire shared cut datum is JUST the common j (and these forced tags); the true complement half-turn acts trivially on it. In canonical oriented magnetic order the radial slot swap across the six normalized cut cups costs epsilon_j^6=1, and equivalently the complement-transported real tag conventions make this equality exact. There is no residual antisymmetric half-cut sector in this precise exterior condition.

Assume now h_t=h_(t^c), as occurs in the actual reflected curved area family (and its uniform separated subpatch). Let H_R be the genuine countable half-cap Hilbert space: its 15 interior slice-color labels may be ANY nonnegative half-integers compatible with the fixed h and the six zero boundary slice legs, and each of twelve cap tetra uses its entire actual invariant tag space. The complement identifies the other half with conjugate(H_R). The actual physical cap subspace with cut labels zero is exactly
    range(P_C) = H_R tensor conjugate(H_R).
This is a Hilbert tensor product, not a further restriction to complement-equal noncut spin configurations. In particular arbitrary entanglement and offdiagonal pairs of the two half labels are included. There are thirty unrestricted internal slice labels over both halves. At the twelve triangles touching the cut, one slice leg is fixed zero, so their tag rank is at most one, but at the other twelve all actual four-leg shapes remain.

For fixed j and any fixed half-cap input/output labels the ordinary R half transfer A_j is well-defined by the same half amplitudes as before. Its four interior radial colors are unrestricted subject to Gauss; for these fixed colors and j their possible differences from the cut j are bounded along the connected half, hence only finitely many interior radial assignments survive. Integrate every actual vertex and sum every finite side identity. Include the shared radial HALF weights d_j^3 for six cut vertices, all appropriate internal face and cap normalization weights; the zero cut slice weights equal one. This is a matrix on the genuine half-cap labels, with no proof of boundedness assumed at this stage.

The original full unmarked T_h, when restricted ONLY at its two exterior ends by P_C, has the exact fixed-coordinate formula
    P_C T_h P_C = sum_(j>=0) A_j tensor conjugate(A_j).            (1)
The positive sign and unpermuted shared index are exactly the actual cut-zero consequence above, including the complete physical radial sum and all normal integrations. The same formula is the ordinary reflected untwisted disk double, under the natural identification of the independent half-cap labels. Therefore the two honest sewn link transfers are EXACTLY equal on these cut-zero exterior spaces as matrix elements, not merely at j=0 or in a finite cutoff. The two complexes elsewhere have different boundary triangulations as documented previously. This is a nontrivial positive sector in which their actual twist makes no difference. It neither supposes the whole original T is positive nor silently discards the other colors at its internal tetrahedra.

## 2. Infinite-label CP proof from true compact transfer (not a finite color model)

Vectorize H_R tensor conjugate(H_R) as the Hilbert space of Hilbert-Schmidt operators S_2(H_R), with its physical counting normalization. Write Phi for P_C T_h P_C in this Hilbert-space identification. The full physical T_h is compact and self-adjoint from the ordinary uncut estimate, hence so is its compression. Put rho_C=||Phi||. The crucial point is that the formal half matrices in (1) need not be assumed summably bounded a priori. They actually give a CP map on the infinite label space as follows.

For finite-support half-cap vectors u,v, the exact full ordinary matrix element on their paired rank-one cap states yields
    sum_j |<v,A_j u>|^2
       = < v tensor conjugate(v), (P_C T_h P_C)(u tensor conjugate(u)) >
       <= rho_C ||v||^2 ||u||^2 .
In particular EACH half matrix A_j has bounded sesquilinear form and extends uniquely to a bounded operator on H_R of norm <=sqrt(rho_C). This step relies on the genuine full radial equality and its noncanceling cut pairing, not an independent claim about half-operator spectra.

Define partial maps on Hilbert-Schmidt operators
    Phi_N(X)=sum_(2j<=N) A_j X A_j^dagger .
Every such finite partial map is completely positive. For X positive with finite support in the physical label basis, the exact (1) tested on ANY positive finite-support Y gives
    <Y,Phi(X)-Phi_N(X)> = sum_(2j>N) Tr(Y A_j X A_j^dagger)>=0 .
All equalities here concern only finitely many external matrix entries, so the established absolute radial sum applies. Testing on finite-support rank-one Y proves 0<=Phi_N(X)<=Phi(X) in genuine operator order; the right side is a bounded HS operator because it is the vectorized full compact transfer applied to X. Consequently ||Phi_N(X)||HS<=||Phi(X)||HS<=rho_C||X||HS. For an arbitrary finite-support X, the positive block
    [ |X^dagger|, X ; X^dagger, |X| ]
is the ordinary polar-decomposition identity. Applying the block-diagonal Kraus family gives the HS Cauchy inequality
    ||Phi_N(X)||HS^2 <=
      ||Phi_N(|X^dagger|)||HS ||Phi_N(|X|)||HS <= rho_C^2||X||HS^2 .
Here positive-block factorization as in the previous half-band proof gives the middle bound. Both absolute operators remain finite-support. Thus Phi_N is uniformly bounded on the ENTIRE HS completion by density, independently of N.

The full entry identities imply weak HS convergence Phi_N(X)->Phi(X) on the finite-support dense domain. For positive finite-support X the difference C_N=Phi(X)-Phi_N(X) satisfies 0<=C_N<=Phi(X). Hence
    ||C_N||HS^2 <= <Phi(X),C_N>HS ->0 .
The inequality follows by positivity of Tr(C_N[Phi(X)-C_N]), which is legitimate for two HS positive factors. Strong convergence follows on all finite-support operators by linear combination of four positive ones, and then on all HS operators by uniform boundedness and density. Each finite matrix amplification converges as well (finite sums of HS coordinates), so cone closedness proves that Phi really is completely positive on these HS matrix levels. This is not simply asserting a formal Kraus sum converges on an infinite label Hilbert space.

In particular we have an actual positive-shape transfer with all internal slice colors and shape tags unobserved, for every finite h in this reflected family. It is CP on its mathematical matrix cone, not automatically a trace-preserving or unital quantum probability channel. It describes the exact ordinary projected spin-foam transfer without changing any local amplitude.

## 3. Positive spectral end and genuine measured-depth convergence in this infinite sector

Because Phi is compact and self-adjoint, if it is nonzero its maximal modulus is an actual eigenvalue modulus. For Hermitian X, each finite Kraus map satisfies
    |<X,Phi_N(X)>| <= <|X|,Phi_N(|X|)> .
For a finite-rank Hermitian X this follows by diagonalizing it and replacing its real eigenvalue products x_a x_b by |x_a x_b| in the Kraus squared-matrix-entry expression; it extends to arbitrary HS Hermitian X by finite-rank approximation and boundedness. Passing to the proven strong limit gives the exact inequality for Phi. A nonzero Hermitian eigenoperator exists at either real maximal-modulus eigenvalue, since Phi preserves Hermiticity and at least one Hermitian part of its eigenvector is nonzero. The absolute operator has the same HS norm. The above inequality makes its positive Rayleigh quotient attain the spectral maximum. Thus rho_C itself is a genuine POSITIVE eigenvalue of Phi and one can choose a positive semidefinite HS Perron eigenoperator Y. This proof requires no finite label cutoff, primitivity or assumption of positive matrix entries for arbitrary tag vectors. It does not rule out an equally negative peripheral eigenvalue or prove a faithful or unique Perron shape in all sectors.

At a fixed h with rho_C>0 write S_C=Phi/rho_C. For the exact repeated measured refinement with each intermediate cut only constrained to zero slice colors (all interior spins and tags at every cut summed), the transfer is S_C^k. Its physical adjacent-depth mean (S_C^k+S_C^(k+1))/2 converges in operator norm to the positive top spectral projector: the -1 branch is killed exactly, all other compact-spectrum moduli below one are separated from one at that fixed h. Each average is CP; its norm limit remains positive on the same matrix cone. A positive faithful HS preparation X (e.g. a positive diagonal with square-summable strictly positive eigenvalues) has positive overlap with the nonzero PSD Perron direction Y. Thus its normalized measured adjacent-depth response tends to the nonzero positive value ||P_+X||HS^2 (for a unit X). This is genuine positive fixed-exterior refinement evidence in an INFINITE physical slice/tag space, not an imposed finite-dimensional shape toy. It is an eigenstate/adjacent-depth assertion, NOT a statement that arbitrary measured or unmeasured cap geometry is preserved at the joint semiclassical limit.

## 4. Same separated growing-h physical box: this broad cut-zero sector is nonzero with a true lower

An explicit sparse cap vector INSIDE the much larger infinite cut-zero space gives a polynomial lower on its positive spectral end. It uses the same true separated h geometric area-coordinate box and four strict physical three-cell path representatives wholly within R:
    ((2,6,14),(2,6,7),(4,6,14)),
    ((4,5,7),(4,5,13),(4,6,7)),
    ((1,5,7),(1,3,7),(1,5,13)),
    ((2,3,11),(1,3,11),(2,3,7)).
These and their four actual complement paths cover the 24 real cells exactly once. At each center activate its two genuine shared edges with its leaves, assigning each active slice color the leaf's actual h, identically on both caps; all other slice colors zero. The resulting 16 active edges are ENTIRELY off the six-edge cut. The other twenty form a connected primal graph, so on this one cap state all fourteen radial spins actually share a common j. The four exact squared Heron triples at the tilted reference are
    (52962000,15147600,45084000),
    (7269600,19874400,7269600),
    (40357200,40357200,52962000),
    (19874400,45084000,15147600).
Their strict square-root triangle inequalities are independently verified; they persist on a sufficiently small TRUE area-coordinate box, where all adjacent h may be kept separated. The rounded integer h and cap tags are physically admissible, with two leaves bivalent and each center a strict trivalent invariant.

For this basis state, the actual j=0 component of (1) has all internal radial colors zero by the connected inactive graph. Every one of the 16 actual leaves is an ordinary full positive triangle U_h>=c J^-5/2, every one of the eight centers a strict positive two-path theta Q>=c J^-5 by whole-theta-shape-gram-floor.md, and every side tag a normalized cup. The half amplitude at j=0 has no extra internal radial cancellation. Its square makes the normalized full cap diagonal at least J^(16-16*5/2-8*5)=J^-64, where the true exterior half-face product is J^16. Hence for these same separated growing-h sectors
    c_gamma J^-64 <= rho_C = lambda_+(Phi)
       <= lambda_+(T_h) <= rho_h <= C J^-1/288 polylog J .
This is an explicit positive comparison INSIDE the larger cut-zero space, not a claim that its upper positive eigenstate is one of the sparse paths. The lower and upper remain widely separated and no O(1) normalized semiclassical propagation is inferred.

The full logarithmic-regulator estimates already established for arbitrary label transfer restrict to this broad cut-zero sector, with its positive lower giving the relative J^69 factor. Its cutoff rank prefactor improves as well: only 30 free slice colors and only 12 possibly nontrivial tag ranks (the other 12 cut-touching tetrahedra have a zero leg). Thus its total-log budget L cutoff rank is <=C J^42 (1+H+L)^30 2^L rather than J^60. All intermediate internal colors remain summed in the exact iteration. This is a broad positive sector for true growing-h data independent of the earlier sparse-graph finite connector band.

## 5. Actual UNMEASURED refinement: a precise positive Schur correction

Finally distinguish the true repeated unmarked T=T_h from the measured cut-zero transfer Phi=P_C T P_C. Let P=P_C, Q=1-P, and use the complete operator blocks
    T = [ Phi, B^dagger ; B, D ],  B=QTP, D=QTQ .
The full T is the ordinary self-adjoint compact map; B can be nonzero and no invariance of the cut-zero state space is assumed. Direct multiplication gives the EXACT two-band identity
    P T^2 P = Phi^2 + B^dagger B >= Phi^2
in quadratic-form order on the cut-zero subspace. Thus every actual unmarked two-band return has a positive excess over the corresponding measured cut-zero return; the excess is the norm squared of the genuine outgoing nonzero-cut component. This is true for arbitrary shape/tag superpositions in P, not only the positive matrix cone. Equality for a vector holds exactly when its physical one-step leakage into Q vanishes.

There is also an independent ALL-DEPTH unmarked correction with no sign assumption. For any real z>rho_h=||T|| the inverses are bounded and positive. The usual Schur identity gives, on the actual P Hilbert space,
    P(zI-T)^(-1)P =
       [zI_P-Phi - B^dagger(zI_Q-D)^(-1)B]^(-1).
The inverse Schur denominator is positive, and its subtracted self-energy Sigma(z)=B^dagger(z-D)^(-1)B is positive. By order-reversal of inversion of strictly positive operators,
    P(zI-T)^(-1)P >= (zI_P-Phi)^(-1) .                           (2)
This is a direct physical coarse-graining relation, not a changed transfer operator. The left inverse is the norm-convergent z^(-1) weighted sum of every actual unmarked power T^k; the right sums the corresponding powers with only cut zero projected each time. Thus the complete geometrically weighted all-depth unmarked response has a positive feedback correction relative to the positive reflection sector, even though individual signed odd-depth amplitudes need not obey a termwise inequality. Equality as operators in the Schur correction holds exactly when B=0. This does not claim coefficientwise domination of P T^k P by Phi^k for k>2, for which ordinary powers are not operator-convex.

For a positive Perron unit vector of Phi with eigenvalue rho_C, its actual full Rayleigh value is rho_C; by ordinary convexity of x^(2k) on the real spectrum,
    <psi,T^(2k) psi> >= rho_C^(2k)
at EVERY true unmarked even depth. This is positive full-unmarked persistence of an actual reflected eigenstate even if the outside-cut sector couples. The relative normalized lower is (rho_C/rho_h)^(2k), not guaranteed O(1) in the semiclassical joint limit. A nonzero B on this vector would also give a strict positive spectral-end increase in the full two-dimensional variational span of psi and Bpsi, but the existence and size of that leakage for the actual positive Perron mode is not proved here. These statements provide a concrete relation between positive reflected refinement and the unmeasured full transfer without making up global positivity or an invariant subspace.

Verification: CutZeroReflectionTransfer.lean checks the actual connected cut and off-seam path packing, true Heron triangle margins, cap coordinate counts and cleared powers. cut-zero-reflection-transfer-replay.py independently executes these exact graph/shape/routing checks. All operator identities above use the genuine previously verified analytic transfer and positive local theta comparison; the CP limit, compact HS positive-eigenoperator argument, and full Schur-resolvent statements are analytic functional analysis with explicit domains, not claims to have kernel formalized every Lorentzian integral.
