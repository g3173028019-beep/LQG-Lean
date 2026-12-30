[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual all-even and eventually all-odd unmeasured coherent two-dimensional propagation between fixed real curved geometric cap spans

The prior reflected-causal-logical-kraus.md proves a true complete half-map combination of the original EPRL band invertible after endpoint compression between the two-dimensional coherent cap spans U_J and V_J of two same-seam, opposite-curvature REAL vacuum length-stationary pairs. Here we follow the **whole** actual half map through arbitrarily many ordinary unmeasured bands. We obtain a guaranteed coherent identity component under a contractive endpoint filter for ALL even return depths, and for ALL sufficiently large odd depths between the SAME fixed actual U_J and V_J. In the latter case invertibility is not assumed to persist from one depth: a genuine exterior-square compact spectral argument rules out eventual determinant cancellations. All intermediate physical slices remain unrestricted, including the arbitrary other colors and shapes in the active actual seam blocks. A CP-order coherent component is not a lower on the full channel's unfiltered fidelity.

## 1. Genuine alternating paths on the full Hilbert-Schmidt direct sum

Fix the actual nominal h and a sufficiently large J and fixed finite nonzero gamma, and choose the genuine normalized coherent source/output half vectors u_±,v_± as in the previous construction. Let A be the true diagonal Kraus combination M_d, defined on the WHOLE H_s→H_t and including every unshared radial spin, side identity and real group integral in each underlying ordinary half. It is not its endpoint U→V compression. The original normalized full CP self-adjoint transfer is S=Phi_h/rho_h. Put a=A/sqrt(rho_h). Since the actual shared test direction is a legitimate unit Kraus combination, S_(t,s) dominates Ad_a in CP order. By the actual full self-adjoint Kraus reversal, S_(s,t) dominates Ad_(a†) in the same order. Other seam-block transitions of S are untouched. In particular ||a||<=1. This genuine a is compact, as for each actual half Kraus map in metric-odd-depth-kraus.md and its finite tested combination (or directly from the complete compact CP bound).

Set b=a†a on the entire H_s and d=a a† on the entire H_t. They are ordinary positive compact contractions. Composing the above two genuine CP lower terms, not inserting cap-state projections between them, gives for every k

    S^(2k) >=_CP Ad_(b^k)   on H_s->H_s,
    S^(2k) >=_CP Ad_(d^k)   on H_t->H_t,
    S^(2k+1) >=_CP Ad_(a b^k)  on H_s->H_t.

Here each rectangular path map is extended by zero on other actual direct-sum source blocks; the comparison is with the corresponding original full physical block. Each lower term is a true composition of complete half maps. Complete positivity of the differences and composition with the unchanged S factors justify the inequality on every positive matrix, also with any untouched finite reference quantum system. Thus despite making use of a particular legitimate lower path, at no intermediate time does the argument measure or constrain physical cap states, local spins, or shape tags.

Let U=U_J,V=V_J be the fixed two-dimensional actual coherent spans. The true one-band endpoint singular floor gives

    c_0=P_V a|_U,     sigma_min(c_0)>=sqrt(r),
    r=kappa_J²/rho_h>0,    kappa_J>=c_gamma J^(-375/4).

Since a is a contraction necessarily 0<r<=1. The same statement is valid using the real antidiagonal test instead; here fix one A throughout. No claim that r is of order one is made.

## 2. ALL even return depths for an unknown coherent state on either actual span

By the physical endpoint lower and absence of restrictions on the intermediate a output,

    <u,b u>=||a u||² >=||P_V a u||² >= r ||u||² for every u in U.

Likewise <v,d v>=||a† v||² >=||P_U a†v||²>=r||v||² for every v in V. For any unit vector u in U the actual positive spectral probability measure of b on [0,1] gives, by Jensen's inequality for the scalar convex function x^k,

    <u,b^k u> >= (<u,b u>)^k >= r^k    (k>=1).

This argument applies to ALL coherent superpositions within U, not just the two basis rays. Consequently the actual endpoint compression B_k=P_U b^k|_U is positive definite with B_k>=r^k I_U, and similarly D_k=P_V d^k|_V>=r^k I_V. Note carefully that B_k is NOT (P_U b P_U)^k. It retains all true shape and color propagation in the full H_s between insertions of b. The analogous statement holds for D_k.

Compress the actual S^(2k) only at its endpoints to U. Its map dominates Ad_(B_k) by section 1. The ordinary bounded endpoint filter L_k=r^k B_k^-1 on U is a contraction. Therefore after this endpoint filter the actual full normalized depth-2k return map on U has an exact completely positive identity component of weight r^(2k):

    Ad_(L_k) [ P_U S^(2k)( X ) P_U ] >=_CP r^(2k) X.

The same exact identity-component result holds on V with D_k. As a CP-order comparison this is true for an unknown coherent two-dimensional density matrix, mixed states and arbitrary external reference entanglement; it does not assert that other contributions fail to degrade the conditional output. For k=0 the ordinary identity is immediate. The bound uses the actual full rho_h, not the radius of the 2x2 matrix. Its power can decrease extremely quickly with k and J, so this does not establish continuum-time memory of order one.

## 3. ALL sufficiently large odd depths, same V: actual determinant spectral argument

For the cross propagation define the actual two by two matrix c_k=P_V a b^k|_U. Its entries include the true intermediate shape and colour sums of the whole alternating path. The preceding Jensen argument controls returns but cannot directly exclude phase cancellation of c_k. To do so consider the ordinary Hilbert exterior squares Lambda² H_s and Lambda² H_t, with normalized wedge product vectors

    x = u_+ wedge u_-,    y = v_+ wedge v_-,

which are unit, since the respective actual vectors are orthogonal. Let B=Lambda² b and A2=Lambda² a. They satisfy B=A2† A2, are compact, and are contractions; compactness follows either by finite-rank approximation of the actual compact a or its singular decomposition. In particular B is positive, not an exterior square of the indefinite physical Hilbert operator S.

The determinant is EXACTLY the wedge matrix element

    delta_k = det(c_k) = <y, A2 B^k x> .

This follows from the usual wedge determinant identity and functoriality of exterior powers: Lambda²(a b^k)=A2 B^k, without projections in the middle. At k=0 the actual one-band invertibility gives |delta_0|>=r. There is no zero spectral contribution because ker B is annihilated by A2. Decompose the positive compact B spectrum into distinct lambda>0 and its eigenprojections P_lambda. Then

    delta_k = sum_(lambda>0) lambda^k d_lambda,
    d_lambda=<y,A2 P_lambda x>.

The terms at k=0 are absolutely summable: the A2 P_lambda x are mutually orthogonal in the range subspaces, so by projection of y and Cauchy their absolute sum is <=||y||||A2 x||<=1. Since delta_0!=0, a largest positive eigenvalue lambda_* of B with d_lambda_*!=0 exists (compactness with no positive accumulation). Moreover

    |delta_0| = |<y,A2 P_(<=lambda_*) x>| <= sqrt(lambda_*),

since all strictly larger grouped scalar coefficients vanish and A2† A2=B. Hence lambda_*>=|delta_0|²>=r². Dominated convergence of the grouped scalar spectral expansion establishes

    lim_(k→∞) lambda_*^(-k) delta_k = d_lambda_* !=0.

For ALL sufficiently large k the determinant of the actual fixed-endpoint c_k is therefore nonzero and has modulus >=( |d_lambda_*|/2 ) lambda_*^k. No geometric state depending on depth is chosen. Since ||c_k||<=1, the smaller singular value of this actual 2x2 matrix is >=|delta_k|. Take kappa_k=(|d_lambda_*|/2) lambda_*^k and the actual endpoint filter kappa_k c_k^-1: V→U, of norm <=1. By the genuine original CP path bound, the fixed coherent cross depth-2k+1 map after this filter has an exact identity component on U of weight

    kappa_k² >= (|d_lambda_*|²/4) r^(4k).

This means there is a nonzero coherent quantum component in the actual ordinary unmeasured transfer from the same physical curved source span to the same physical curved output span for every sufficiently large odd depth, even for unknown entangled input and not just one chosen ray. The endpoint filter is explicit mathematically but depends on the actual complete matrix, not on a pseudo-unitary interpolation of the classical length geometry. The onset depth and the positive factor |d_lambda_*|² are J-dependent; no uniform bound in simultaneous J,k or nonvanishing principal normalized limit is furnished. Occasional determinant zero at shorter odd depths has not been ruled out (one-band nonzero is already established).

## 4. Relation to the actual full positive spectrum, not only the auxiliary wedge eigenvalue

Let X=(|u_+><u_+|+|u_-><u_-|)/sqrt(2) and Y=(|v_+><v_+|+|v_-><v_-|)/sqrt(2), the real positive unit HS tuples in the two corresponding physical blocks. These are ordinary equal positive geometric fan readouts, not substitutes for the full transfer. The actual cross moment at the odd depth obeys

    <Y,S^(2k+1) X> >= (1/2) ||c_k||_HS² >= |det(c_k)|
                                     >= c_J lambda_*^k

for all sufficiently large k. The middle inequality is the elementary singular-value arithmetic mean inequality for a two by two matrix. Therefore the largest absolute full spectral eigenvalue R with nonzero grouped cross projection between X,Y has R>=sqrt(lambda_*)>=r. By CP all actual same-endpoint cross moments are nonnegative, including even and odd n. As in the previous true spectral bridge argument, their normalized parity limits at R imply that its +R projection coefficient is positive and at least the magnitude of its possible -R coefficient. Thus the actual full ordinary S has a common strictly positive spectral eigenvalue R>=r for these two logical mixture endpoints. In unnormalized full T_h units the scale is >=rho_h r=kappa_J²>=c_gamma J^-375/2. This conclusion is about the real ordinary full spectrum; the exterior-square eigenvalue lambda_* itself is not asserted to be an eigenvalue of S.

The genuine loop returns and fixed cross transport are obtained from positive-order compositional lower paths, NOT from introducing repeated endpoint filters or actual geometric projections between bands. The filters occur solely as a final readout for an unknown logical state. We claim neither Markov-lumpability of the coarse geometry nor the dominance or even nonzero entanglement fidelity of the unfiltered complete output. The distinction between an exact nonzero coherent CP component and actual continuum propagation at significant relative weight is essential.

Verification: CausalLogicalUnmeasuredDepth.lean checks the elementary determinant-floor and depth exponent ledger. Compactness of the complete half map, exact original CP reversal and positive order are the previous genuine EPRL results. The Hilbert exterior-square spectral decomposition, Jensen return bound and endpoint inverse contractions are analytic standard consequences, explicitly stated with their physical spaces and normalization above. No new noncompact integration or full test campaign.
