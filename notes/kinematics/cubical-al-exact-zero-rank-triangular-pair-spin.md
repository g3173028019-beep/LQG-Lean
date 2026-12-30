[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact quadratic zero-volume rank bound for the genuine six-arm cubical AL operator, including scalar and vector output sectors

This gives a stronger quantitative strict-output-domain input for the original HLL/Brown question. On each fixed genuine six-arm spin block, the rank of the exact AL zero projector in each fixed total-spin l=0 or l=1 sector is O(J²), whereas generic regular scalar/covariant blocks have dimension of order J³. The argument is a triangular elimination based on one exact and always injective extremal angular transition of the original signed cubic. No random-matrix rank assumption, positive small-volume gap, removal of an original angular channel, or modified HLL source is made. Summing the actual finite shifted target blocks on the broad high-spin shell gives exact zero-output rank O(J^(6N_v−1)), useful for intersecting genuine small-energy test spaces with the actual strict no-zero-output domain. It does not supply quantitative nonzero singular values for the finite bad-output rows, absolute small clock energy, or a physical point atom.

## 1. Actual pair-spin decomposition and the nonzero raising vector

At an original six-arm cubical vertex use all outgoing angular momentum conventions, reorienting the three incoming arms by the actual source's endpoint flux convention. The actual oriented AL signed cubic up to one fixed nonzero physical scalar is exactly

    Q = epsilon_ijk D_x^i D_y^j D_z^k,
    D_u = J_(u,+) − J_(u,−).

This follows from the half-generic orientation determinant: only triples with one arm in each spatial-axis group contribute, and the signs of the opposite arms factor. Operators on different half-edge pairs genuinely commute. The physical volume is the positive scalar times sqrt(|Q|), so its exact kernel equals that of Q. This is the same signed Q used in the actual HLL scalar and vector target sectors; no replacement volume operator is used.

For one opposite pair with fixed spins j_+,j_- couple to actual total angular spin a ranging in unit steps from |j_+−j_-| to j_++j_-. The binary SU(2) product is multiplicity free. The true difference vector D=J_+−J_- transforms as spin one under the pair's total rotation, so every component changes a by at most one, by ordinary angular momentum tensor selection. Its total-spin raising projection a→a+1 is nonzero for every actual a below its allowed upper endpoint. The following exact polynomial argument includes possible unequal edge spins and all nonzero or degenerate lower endpoint choices.

Write the two spinors of the original representations as u,v. Symmetric polynomial realizations have degrees 2j_+,2j_-, and the unnormalized highest-weight vector of total a is

    F_a(u,v) = [u v]^s u_+^(2j_+−s) v_+^(2j_-−s),
    s=j_++j_-−a,
    [u v]=u_+ v_-−u_- v_+.

All exponents are nonnegative integers at every actual admissible a. This is the genuine highest invariant tensor for that coupled irrep (highest weight a follows because the bracket is invariant and the remaining factors are highest). Apply the real difference raising generator on its two distinct edge factors:

    (u_+ ∂_(u_−) − v_+ ∂_(v_−)) F_a
       = −2s F_(a+1).

The derivatives annihilate the remaining plus-component monomials and act on the invariant bracket with the two opposite signs. For a below the upper endpoint s>=1, so this exact coefficient is nonzero. It is already in highest magnetic weight a+1, and by rank-one selection can only land in the actual a+1 irrep. Thus the reduced coefficient is nonzero; all standard normalization factors relating this polynomial representative to true Hilbert-unit highest lines are strictly positive and cannot introduce a zero. No lower singular estimate or spin-independent normalization is needed here.

## 2. The original all-three-raising cubic row is injective

Now first couple the x,y,z opposite pairs to actual total spins (a,b,c). Each coupled pair factor is an irreducible SU2 module. Use independent auxiliary polynomial variables x,y,z to realize these three irreps (these are the polynomial realizations of the total pair spins, not extra physical edges). Their tensor product is the polynomial space of respective degrees (2a,2b,2c). The projected difference-vector component taking pair spin a to a+1 is, by Wigner–Eckart uniqueness/multiplicity-free coupling, a nonzero scalar multiple of the canonical equivariant multiplication by the degree-two spin-one polynomial in x; the same for y,z. This follows since V_1 tensor V_a contains V_(a+1) with multiplicity one, and the polynomial multiplication map is the nonzero highest-spin projection. The preceding actual highest-vector coefficient proves the physical scalar multiple is nonzero whenever a is not at maximum. Choice of Cartesian/spherical vector convention only changes common invertible spin-one coordinate transformations consistently in all three pair factors.

Contract the three such raising tensors against the actual epsilon in Q. In the auxiliary polynomial variables their contraction is multiplication by the unique invariant tensor of three spin-one factors, realized as

    P(x,y,z) = [x y] [y z] [z x]

times a fixed nonzero scalar and the product of the three nonzero physical reduced coefficients. To see uniqueness, V_1 tensor V_1 contains spin 1 once, antisymmetrically, and coupling that to V_1 gives the unique spin-zero line. The epsilon contraction is exactly this nonzero invariant; the displayed polynomial has degree two in each variable, is invariant, nonzero and alternating under the pair exchange, hence spans that same line. The invariant polynomial ring over C has no zero divisors, so multiplication by this polynomial is injective on the ENTIRE source tensor product at respective spins (a,b,c). It maps to respective spins (a+1,b+1,c+1). It also commutes with the common SU(2) action, since the multiplying polynomial is invariant. In particular its restriction to ANY fixed total-spin l isotypic sector, including ALL multiplicities and magnetic coordinates, is injective. This covers both l=0 true scalar output and l=1 true covariant vector output, rather than just one favored particular local intertwiner.

Every other Q contribution differs in at least one pair's spin shift (per pair only −1,0,+1 are allowed); none can alter or cancel THIS actual all-plus block. This proves exact injectivity of the genuine rectangular block Q_(a+1,b+1,c+1←a,b,c) whenever all three pairs are below their respective upper endpoints. It is a specific physical matrix element of Q, not an appended diagonal gauge condition.

## 3. Exact descending triangular elimination and zero rank

Fix the six true edge spin labels and total spin l. Decompose the actual local isotypic carrier into the orthogonal blocks labeled by admissible triplets (a,b,c) of pair spins. Let B be the sum of the boundary blocks where at least one pair equals its corresponding upper sum j_++j_-. We claim projection to B restricted to ker Q is injective.

Indeed, suppose a nonzero vector in ker Q has zero all-boundary components. Choose its lexicographically largest nonzero support triple (a,b,c), therefore interior. In the real row at (a+1,b+1,c+1), every possibly contributing source (a',b',c') must satisfy a'≥a,b'≥b,c'≥c, by the genuine pair spin shift limits ±1. If any coordinate is larger, that source is lexicographically larger and has zero coefficient by maximality. No source with a smaller coordinate can hit this row. Thus only the selected source block contributes. Its all-plus rectangular injectivity proved above implies the row output nonzero, contradiction. Empty target sectors are not a loophole: if the original source has a nonzero total-spin-l fiber, the already proved injective invariant multiplication supplies a vector in that target fiber with the same l. If a pair is at its maximum it was part of the boundary by definition. Consequently, for every actual fixed label block,

    dim ker(Q|total l) <= dim B.

Uniform explicit bound: let all six doubled spins be at most 2J in consistent units. Each pair-spin range has at most 4J+1 allowed values (a conservative bound, valid also at lower equality or half-integer endpoints). The number of boundary triples is at most three times (4J+1)^2. For any actual triple (a,b,c), the multiplicity of total spin l is at most 2l+1: the intermediate spin coupling a,b must lie in [|c−l|,c+l] by coupling with c to l, and every binary coupling occurs once. Including the magnetic factor 2l+1 gives total isotypic dimension at most (2l+1)^2 per triple. For l=0 or l=1 this is at most nine. Therefore

    rank 1_(Q=0) on total l <= 27(4J+1)^2.

This is an exact kernel bound on every such actual six-spin block, independent of equality/disparity of opposite colors, of generic classical closure assumptions, and of possible exact zero eigenvalue degeneracies. The rank may be smaller, and if an entire pair range is just one value the bound simply includes all its admissible triples. The proof is for exact zero, NOT for the positive spectrum near zero; it makes no statement about the smallest nonzero singular value of Q or its fractional powers.

## 4. Consequence for the original strict HLL/Brown signed-output finite matrices in a broad shell

Fix the actual finite periodic cubic graph with N_v vertices and 3N_v independent oriented edges, and use the broad physical spin shell a J<=j_e<=b J, with fixed constants a,b. All original scalar C_v and vector D_(a,v) signed words at this graph have bounded finite external spin shifts, including the true full Lorentzian products and original adjoints. Their actual enlarged target labels therefore still lie in a broad O(J) shell. For each fixed target label assignment the Gauss multiplicity at non-vector sites is O(J³); at the covariant vector site the whole l=1 isotypic is also O(J³). This follows directly from the triple-pair multiplicity count just used, even without the generic stationary-phase lower bound. The actual half-edge invariant-factor decomposition makes these local dimensions multiply. The rank of the joint bad-output event 'some local V exactly zero' on each such target assignment is at most a fixed sum over N_v vertices of O(J²) times O(J³)^(N_v−1), hence O(J^(3N_v−1)). There are O(J^(3N_v)) choices of all actual shifted edge labels in the broad shell, with the half-integer counts included. The fixed finite number of original scalar/vector target rows only changes the constant. Thus the rank of the ENTIRE exact zero-volume bad-output projector over all those genuine target rows is

    O(J^(6N_v−1)).

The generic broad input shell rank has the previously established positive leading order J^(6N_v). This exact one-power saving does not require choosing an arbitrary fixed positive bad-volume cutoff δ before J grows. Compose each original signed source row W_r with this exact bad-zero projector, and denote the genuine finite joint matrix S_J^zero. Its rank has the same upper bound regardless of how it mixes source labels and irrespective of the Euclidean/Lorentzian cancellation. Consequently any actual finite test subspace of the broad input shell with dimension larger than C J^(6N_v−1) has a nonzero exact intersection with ker S_J^zero, by rank-nullity. The dimension lower bound is its own dimension minus that bad rank. Every vector in this intersection has ALL original signed outputs supported on nonzero actual local volumes. On its finite genuine enlarged support the inverse-volume weights are finite, so it is in the strict absolute output-inverse-volume domain at fixed J. This uses the actual theory's strict zero-output requirement, not a regulated inverse or a finite-Hamiltonian projection.

This deterministic kernel-rank estimate sharpens the earlier rank fraction idea specifically for exact zero outputs and can be combined with quantitative small-clock-energy subspaces if such a subspace's rate outruns the one-power rank loss. It does NOT say that merely superpolynomially small zero-row residual implies small distance to the true kernel (nonzero small singular values of S_J^zero still matter for a prescribed state). It does not produce a uniform cutoff on nonzero small volume, absolute small mean energies at fixed physical volume, or any true noncollapsed common Gaussian/Brown zero atom. These remain the genuine downstream questions. The present proof is a full exact angular null-rank estimate on the actual scalar and vector target sectors, without stationary phase or finite rounded matrix data.

**Verification boundary.** Lean checks the three-coordinate triangular order and fixed low-l multiplicity arithmetic. The actual two-spin highest-weight derivative, SU2 equivariant invariant polynomial multiplication injectivity, lexicographic elimination, and broad-shell graph dimension arguments are exact analytic/representation-theoretic proofs on the true original angular matrices.
