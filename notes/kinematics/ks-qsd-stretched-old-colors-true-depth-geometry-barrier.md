[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual stretched old-color geometry needs linear graph depth to become a regular three-dimensional metric

The true high-spin stretched family (j,j,j,3j) has exactly zero initial AL volume, but ordinary Euclidean one-arc departures are nonzero and their selected target volume is positive yet small relative to j^(3/2). There is a stronger, purely genuine magnetic/history statement: for ANY actual retained graph derived from those same stretched old middle colors by sublinear (o(j)) genuine angular arc depth, every Gauss-invariant state has asymptotically rank-one flux Gram and vanishing normalized AL volume. Neither a clever angular coherent dressing nor an entangled superposition over all such histories can produce a regular three-dimensional metric before the actual local arc depth becomes order j. This is an exact geometric requirement of the original surrounding-star sectors, not a claim about the elapsed physical time required to reach that depth.

## Actual current spin deficit is controlled by the true radial endpoint budget

Take the original true four-ray old middle colors (j,j,j,3j) and a genuine locally retained radial history of m attached fundamental extraordinary arcs, with all still present original segments nonzero. Each actual arc contributes one spin-half endpoint on each of its two incident old ray groups. If m_r is the number of such endpoints on ray r, then sum_(r=0..3) m_r=2m. Coupling the old middle color with its actual m_r fundamental factors gives the genuine total current inner spin k_r satisfying

    |k_r−j_r| <= m_r/2.

This is the actual SU(2) tensor-product spin shift; no artificial graph word multiplicity or classical sum of spin lengths is used. Gauss invariance at the true active center means the first three spins can couple to L=k_3 (to form a singlet with the fourth). Define K=k_0+k_1+k_2 and the nonnegative spin saturation deficit

    D=K−k_3.

It is nonnegative by the actual triangle/coupling range; it is integral on an invariant fiber. The old stretched colors saturate 3j=j+j+j, so

    D <= (m_0+m_1+m_2+m_3)/2 = m.

This holds in every actual spin-label recoupling fiber of every genuine graph of the specified depth, without any restriction on angular coefficients or which wedge trace occurs. In particular m=o(j) implies all k_r=j_r+o(j), and D=o(j). It is much stronger than guessing that the new arcs generically align with the original spin.

## Exact flux-Gram rank-one approximation on every actual invariant fiber

For a pair of the first three genuine ray generators J_i,J_l, define the nonnegative actual pair-alignment deficit operator

    d_il = k_i k_l I − J_i·J_l.

It is positive: on any actual intermediary representation s<=k_i+k_l, the pair dot spectrum is [s(s+1)−k_i(k_i+1)−k_l(k_l+1)]/2 <= k_i k_l. On the total first-three spin L=k_3 subspace, summing the true pair Casimirs gives the exact scalar identity

    sum_(0<=i<l<=2) d_il
         = [K(K+1)−L(L+1)]/2 I
         = D(2K−D+1)/2 I.

The three individual pair deficit operators need not commute; their positivity and exact total scalar identity nevertheless imply the operator bound for each,

    0 <= d_il <= D(2K−D+1)/2 I.

Thus for m=o(j),

    J_i·J_l / j² = (k_i/j)(k_l/j) I + O(m/j)

in operator norm on that genuine invariant fiber for every pair of the first three rays. The self-pair entries are exactly k_i(k_i+1)/j² and converge to the square of the same normalized lengths. The fourth ray is fixed on the genuine Gauss singlet by J_3=−(J_0+J_1+J_2) in the sense of its actual action on invariant vectors. Therefore the invariant dot products J_i·J_3 reduce exactly to −J_i²−sum_(l!=i,l<3) J_i·J_l (the different ray factors commute, so no product-order adjustment). The fourth Casimir gives the last diagonal entry. Hence the entire normalized old four-face flux Gram tends, in operator norm on these actual spin fibers, to the rank-one matrix

    u u^T,   u=(1,1,1,−3).

For an arbitrary true superposition of such histories and recouplings with depth bounded by m_j=o(j), the same operator-norm bounds are uniform on the orthogonal direct sum of genuine fibers: no Gaussian coherent-state assumption, tensor product across vertices, or finite angular compression is used. The conclusion is a genuinely degenerate collinear geometry, even when all four actual individual spin areas are large. Three independent noncollinear intrinsic normals cannot be reconstructed from it as a nondegenerate tetrahedral metric.

## Signed AL volume bound on the true near-stretched sector

One can quantify the actual fractional AL volume directly, rather than inferring it only from the pairwise Gram. On the first-three representation L=K−D, take the highest magnetic subspace M=L. In the actual tensor product carrier with the eigenvalues of each J_r^z, its states are linear combinations of magnetic configurations with total lowering defect

    sum_(r=0..2) (k_r−m_r^mag)=D.

Each lowering number is consequently between 0 and D. The scalar triple q012=J0·(J1×J2) preserves total L and every M, and its action on the L representation is an operator on multiplicity tensored with identity on magnetic M. It therefore suffices to bound its actual highest-magnetic subspace matrix (not a projection of its invariant angular dynamics to highest weights). Expand the scalar cubic as the six terms with one z generator and two transverse generators. On these magnetic states the z norm at any ray is <=k_max. The genuine raising/lowering matrix factors are <=sqrt((2k_max+1)(D+1)); allow one additional fixed lowering in an intermediate stage if applying the two transverse operators in sequence, which only replaces D+1 by D+2. Since different ray factors commute and the term preserves total magnetic weight, this is a direct operator bound on the true highest-weight subspace,

    ||q012|| <= C (k_max+1)^2 (D+2)

with a fixed finite universal coefficient from the six terms. On the Gauss singlet the actual full surrounding signed cubic is Q=4 q012 for the tetrahedral oriented signs, so the same type of bound applies. If D=0 the unique stretched representation has Q=0 exactly, consistent with the earlier source proof. In general,

    ||Q|| / j³ <= C (m+2)/j

for depth m=o(j) (k_max<=3j+m/2). The corresponding actual AL operator satisfies

    ||V_phys|| / (eta^(3/2) j^(3/2))
        <= C' sqrt((m+2)/j).

All constants here are independent of actual angular multiplicity and current spin recoupling in the allowed depth box. Thus normalized actual volume tends to zero on every such genuine sublinear-depth state, not just in a classical coherent picture. The earlier one-arc exact target Q²=n(n+1)²(3n+2) saturates the qualitative conclusion: Q~j² and V_norm~j^-1/2 already occur with a nonzero ordinary Euclidean amplitude.

## Consequence: regular metric support needs genuine linear old-spin depth

To reach an actual current magnetic collar with |Q|>=c j³ (fixed c>0), the same budget requires m>=c' j−O(1) in this stretched-old-color chart, and likewise any fixed lower bound on the missing Gram rank needs an order-j saturation deficit. This is a NECESSARY graph/magnetic condition, not a dynamical time estimate. A bounded number of original Euclidean/Lorentzian finite moves cannot reconstruct a regular metric from this stretched-old-color zero-volume sector in the old-spin limit. Genuine histories with order-j or larger depth may allow nondegenerate total inner spin geometry; the proof imposes no obstruction once the depth budget is large enough. It also does not require that a high-spin zero-volume state on *different old colors* be collinear: the stretched old tuple is essential.

In the selected positive-frequency scalar dynamics the actual graph can explore deep histories and the square root is not grade-local; a physical nonzero finite time may already contain order-j or more microscopic arc operations. Thus the result should be used as a precise necessary geometric condition when constructing or comparing nondegenerate-sector recovery, not to claim that any finite physical time evolution is incapable of it. It complements the earlier exact high-spin zero-volume departure and gives a concrete tensor-geometric benchmark for an eventual full regularity propagation calculation. Lean verifies the exact pair-Casimir budget, saturation factorization, fourth Gram relation and endpoint spin budget; the actual invariant spectral order, highest-weight ladder norm and physical volume conclusion are analytical.

