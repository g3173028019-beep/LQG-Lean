[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full physical peripheral coherence algebra across independent curved half geometries

This is a source-free RENORMALIZED GLUING result for the actual full pointwise-mirror EPRL half-history operator, not another scalar pressure inequality. Use any finite collection of the independently variable true half-area geometries constructed in independent-half-area-gram.md, including its actual mixed on-shell curved h_ij. Their complete unmeasured common-normalized transfer is a compact self-adjoint completely positive map on the direct sum of physical half matrix spaces, with common norm the largest true reflected completion pressure. We prove that the ENTIRE true positive peripheral spectrum, including its rectangular cross-geometry eigenoperators, is exactly a finite-dimensional persistent quantum observable algebra after Perron normalization. A maximal-support Perron preparatory state is needed to establish this without dropping possible HS modes with unbounded inverse. We supply that state and the missing boundedness proof. The negative peripheral spectrum also has an exact period-two automorphism classification. This gives a concrete integer-matrix-factor constraint on persistent coherence among different genuine exterior geometries. It is an exact fixed-exterior/fixed-collection gluing theorem, not an asserted uniform near-top continuum limit or a claim that arbitrary unequal half areas saturate the pressure envelope.

## 1. Actual full finite geometry ensemble and the maximal reflected pressure sectors

Choose any finite set of physical twelve-area half geometries i from the open product box with frozen true seam lengths and fixed external spokes. Every mixed pair h_ij in this product is realized by an actual nearby curved Lorentzian Regge solution with the true sole body diagonal solved. For each real shared seam label vector s let H_(i,s) be the complete half-cap Hilbert space, including every allowed internal slice spin and all invariant tags. No two h_i Hilbert spaces are identified simply because their labels are nearby.

As proved in independent-half-area-gram.md, the ordinary complete unmeasured direct sum of T_ij over ordered pairs i,j, with the actual common seam phase convention F(s), is the single actual map
    Phi(X)_t=sum_(s,xi) A_(t,s,xi) X_s A_(t,s,xi)^dagger,
    A_(t,s,xi)=direct_sum_i A_i(t,s,xi)
on
    K=direct_sum_s S_2(direct_sum_i H_(i,s)).
Each half operator sums the original interior radial labels/tags and all Lorentz integrations, leaving six true shared radial labels and their cut tags xi. Geometry indices i are conserved: the (i,j) rectangular block of K is precisely the genuine distinct exterior sector h_ij, not a physical transition changing external punctures. The full map is compact self-adjoint and CP, including every seam change s→t; no cut-zero, reflected-tag measurement, or finite spin regulator has been added. Its norm is
    rho_* = max_i rho_(ii)>0
provided at least one of the actual symmetric completions is nonzero (e.g. include the known matched geometry). Set S=Phi/rho_*. The true common-normalized diagonal blocks S_i=Phi_ii/rho_* are compact self-adjoint CP; the rectangular sector S_ij has norm at most sqrt(rho_ii rho_jj)/rho_*. Thus a closed reducing sector (i,j) cannot contain eigenvalue of modulus one if either reflected pressure is strictly below rho_*. Let I_* consist of exactly those i with rho_ii=rho_*.

The positive peripheral eigenspace, that is ker(S-I), is the actual full unmeasured spectrum of the finite geometry ensemble at its common positive top. It is finite dimensional by compactness. Likewise the possible negative peripheral eigenspace ker(S+I) is finite dimensional. Both are complete HS spaces, not merely bounded half observables. The point of the next construction is to represent all those states by a single legitimate bounded-observable normalization.

## 2. A maximal-support Perron tuple for each genuine reflected completion

First fix i in I_*. Its actual diagonal top subspace
    V_i = {X in direct_sum_s S_2(H_(i,s)): S_i X=X}
is finite dimensional, complex and adjoint invariant, because S_i preserves Hermiticity. Its Hermitian part is spanned by positive top eigenoperators. Indeed for Hermitian X in V_i the earlier CP absolute-operator inequality gives
    <|X|,S_i |X|> >= <X,S_i X>=||X||_2² .
Since S_i is a contraction and |||X|||_2=||X||_2, this Rayleigh quotient saturates the positive end. Thus |X| is itself a positive top eigenoperator. Both positive parts (|X|±X)/2 belong to V_i. Real and imaginary Hermitian parts span the complex space, so one can pick a finite list of PSD eigenoperators Z_(i,l) spanning its Hermitian part. This uses compactness and true CP, not a finite cap truncation or assumed unique Perron state.

Set Y_i=sum_l Z_(i,l) (rescale all these tuples together at the end). It is a nonzero positive top eigenoperator with the following MAXIMAL support/order property:
    any PSD Z in V_i satisfies 0<=Z<=C_Z Y_i
in the whole blockwise operator order, for some finite scalar C_Z. To check this, express Z as a real combination of the finite chosen list, choose C_Z at least the largest absolute coefficient, and subtract; the difference is a nonnegative combination of PSD operators. There is no uniform bound in J implied, but the scalar is finite for the specified physical HS state and holds simultaneously across its infinitely many seam blocks. In particular every positive Perron direction of this actual geometry has support within Y_i.

Define Y on the ensemble by its blocks Y_i for i in I_* and zero otherwise, with global HS norm one. Then Y>=0, S(Y)=Y. Its half-label support at each s is
    K_s^Y=direct_sum_(i in I_*) supp(Y_(i,s)),
where some summands may be zero. Importantly the full physical T has not been projected onto this support by hand. We will prove that this support normalization contains its entire actual modulus-one sector.

## 3. Full rectangular peripheral eigenoperators become BOUNDED observables

Let X be an actual HS eigenoperator of the whole S with eigenvalue z=+1 or -1. Its (i,j) block X_ij is itself an eigenoperator of the same z unless zero. The mixed-pressure result eliminates all blocks outside I_*×I_*. For each remaining nonzero rectangular block, divide it temporarily by its norm and apply the exact equality case of asymmetric-half-pressure.md. Since the two actual reflected pressures equal rho_*, its true mixed normalized contraction attains modulus one. The positive block absolute values are therefore genuine PSD Perron eigenoperators of their respective reflected halves:
    |X_ij^dagger| in V_i,   |X_ij| in V_j .
This conclusion applies also for the negative extremal sign, by the same weighted actual half-Kraus Cauchy equality; it does not require an assumption that S_ij is positive as a Hilbert matrix. It includes arbitrary HS rectangular superpositions over the actual seam labels. For i=j it also follows directly from the absolute-operator inequality above.

By the maximal order property there is a finite C_ij such that these absolute values are bounded respectively by C_ij Y_i, C_ij Y_j. Use the exact positive polar-decomposition block
    [ |X_ij^dagger| , X_ij ; X_ij^dagger , |X_ij| ] >=0.
Adding the two positive diagonal differences yields
    [ C_ij Y_i , X_ij ; X_ij^dagger , C_ij Y_j ] >=0 .
Positive block factorization (Douglas lemma) then gives a bounded tuple W_ij between the actual support half spaces, with uniform norm <=C_ij, such that
    X_ij = Y_i^(1/2) W_ij Y_j^(1/2) .
This is valid at each s including singular Y blocks; the factor follows from positivity and dense support, not from naively applying an unbounded Y^(-1/2). Bounds are uniform over all s because the dominance constant was a bound on the entire HS tuple. There are finitely many geometry indices, so the collection of rectangular W_ij assembles into a bounded operator tuple W on K_s^Y, with finite supremum over s. This proves:
    EVERY actual HS eigenoperator of S at z=+1 OR -1 belongs
    to the range of Gamma_Y(W)=Y^(1/2) W Y^(1/2)
    on the BOUNDED support algebra M=product_s B(K_s^Y).      (1)
There are no missing peripheral modes supported on arbitrarily small positive eigenvalues of Y. Gamma_Y is injective on M because Y^(1/2) has dense range on its support. This is stronger than the earlier result that bounded normalized observables embed into the HS physical transfer: we have proved the needed surjectivity ON THE FULL ACTUAL PERIPHERAL SPECTRUM. Importantly we make no such bounded inverse assertion for general subperipheral or near-peripheral eigenvectors.

## 4. Exact unmeasured positive and period-two gluing algebras

Apply the previously established actual Perron normalization with this particular Y. Its bounded transformed Kraus maps C_(t,s,xi) are defined by
    A_(t,s,xi) Y_s^(1/2) = sqrt(rho_*) Y_t^(1/2) C_(t,s,xi),
with the genuine Douglas support construction. They preserve the individual geometry label i because original A and Y are block diagonal in i. The actual normal unital CP map
    E(W)_t=sum_(s,xi) C_(t,s,xi) W_s C_(t,s,xi)^dagger
on M satisfies the exact physical normalized conjugacy
    Gamma_Y(EW)=S Gamma_Y(W).
Its stationary faithful normal state on the support is omega(W)=sum_s Tr(Y_s² W_s); sum_s Tr(Y_s²)=1. It is the true full normalized gluing channel, not imposed decoherence of geometric h data. The symmetric equilibrium inner product inherits the actual self-adjoint S. By (1) and injectivity, the maps Gamma_Y identify exactly
    F := { W in M : E W=W }             with ker(S-I),
    G := { W in M : E² W=W }            with ker(S²-I).
Thus both are FINITE DIMENSIONAL. The first includes all positive-top cross-geometry eigenoperators even if their naive formal inverse would have looked unbounded. The second includes the entire genuine modulus-one space, since S is self-adjoint. There are no missing normalizable eigenoperators beyond these bounded observables.

Both F and G are von Neumann algebras: E and E² are normal unital CP with faithful normal stationary omega. If W is fixed, the Kadison inequalities E(W†W)>=W†W and E(WW†)>=WW† together with faithfulness force equality. The multiplicative-domain theorem then makes products of fixed observables fixed. The same proof applies to E². Weak-star closure of the fixed point spaces is by normality; compactness gives the finite dimension stated above. This is the actual whole persistent observable algebra of the normalized unmeasured amplitude, not the earlier measured cut-zero algebra with support restriction imposed at every band.

On G the restriction of E is an exact order-two *-AUTOMORPHISM. It maps G into itself, its inverse is itself, and it is UCP on G. To see the multiplicative claim directly, apply its Schwarz inequality to W in G, then apply E and use its Schwarz inequality for E(W):
    W†W >= E(E(W)†E(W)) >= W†W .
We used that W†W belongs to the algebra G. Equality and the injectivity of E on G give the Schwarz equality for W; similarly for WW†. Hence E is multiplicative and *-preserving there. Its +1 fixed subalgebra is precisely F. The -1 eigenspace G_- is a genuine period-two observable sector: products of two such observables are positive-parity fixed, and a product of one positive and one negative lies in the negative subspace. It is generally not a subalgebra itself. Gamma_Y maps G_- onto the actual negative-peripheral spectrum ker(S+I). This makes a rigorous distinction between genuinely persistent, common-normalized propagation and an alternating amplitude. The actual adjacent-depth mean (S^k+S^(k+1))/2 converges in full Hilbert operator norm to the projector onto ker(S-I); it kills exactly the possible -1 alternation, as compactness separates all other eigenvalue moduli at fixed exterior data.

## 5. Exact integer constraints on genuine cross-geometry persistence

For each i in I_* let P_i in M be the true geometry-label projection to supp Y_i across all s. They are orthogonal projections adding to I_M. Because the actual transformed half Kraus maps preserve i and E is unital, E(P_i)=P_i. Thus P_i belong to F and also G. These are real conserved puncture geometry labels of the enlarged half family; their corner coherences are the physical rectangular full h_ij sectors, not fictitious dynamics changing h.

By finite-dimensional von Neumann algebra classification,
    F isomorphic to direct_sum_a M_(d_a)(C).
Under this isomorphism each P_i becomes an orthogonal projection of rank r_(a,i)>=0 in each factor, and sum_i r_(a,i)=d_a. Since the P_i need not be CENTRAL in F, it matters which factor they occupy; we do not replace this by a commutative list of pressures. With Gamma_Y intertwining the h-label corners, the actual positive top multiplicity in the complete T_ij equals
    m^+_(ij) := dim_C ker(T_ij-rho_* I)
              = dim_C(P_i F P_j)
              = sum_a r_(a,i) r_(a,j).                      (2)
If i or j is outside I_* the multiplicity is zero. All dimensions here are for the original full norm-normalized EPRL ensemble. Formula (2) is exact, including the original countably infinite spin/shape spaces. It follows that the matrix of true PLUS-peripheral coherence multiplicities is a positive semidefinite Gram of nonnegative integer rank columns. In particular m^+_(ij)^2<=m^+_(ii)m^+_(jj). The full positive top rank is
    sum_(i,j) m^+_(ij)=sum_a d_a².
This is a constraint on actual accessible geometry-mode content at a common scalar pressure, not simply an estimate of the number of distinct h labels.

If a single true persistent matrix factor spans N distinct geometric half sectors, then d_a>=N and the full positive top rank is at least N². More generally if every pair of N geometry sectors has ANY positive-peripheral cross coherence, each of these N² corners has dimension at least one, so the same lower holds even if distinct factors carry different pairs. Pairwise saturation is not blindly declared a transitive equivalence relation across all sectors: different factors can share a geometry projection and mediate different pairs. Within one matrix factor the usual exact products of matrix units give a coherent noncommutative algebra joining its actual geometries, not merely the equality of their scalar pressures. This provides an exact structural target for geometry preservation in the independent 12-area half family. If no common matrix factor connects a pair, its complete positive-peripheral corner is zero, so its common-normalized adjacent-depth amplitude decays in full operator norm at fixed h, even if its norm happens to saturate via a negative branch. This distinguishes true nonoscillatory geometry transmission from bare norm equality.

For completeness the period-two result has an equally precise rank bookkeeping. Write G as a finite direct sum of full matrix factors. The order-two *-automorphism E permutes these factors in orbits of length one or two, preserving their sizes. On a fixed M_d factor it is inner, implemented by a unitary whose square is scalar; choose its phase so the unitary is an involution. Since E fixes P_i, their ranks in the plus and minus eigenspaces of that involution are r^+_i and r^-_i. This factor's contribution to the physical plus and minus corner eigenspaces is respectively
    m^+_(ij)=r^+_i r^+_j+r^-_i r^-_j,
    m^-_(ij)=r^+_i r^-_j+r^-_i r^+_j.
For a pair of exchanged M_d factors, the fixed projection P_i has matching rank r_i on both under the factor isomorphism. Its contributions to the + and - corner spaces are BOTH r_i r_j (symmetric and antisymmetric identification of the two copies). Summing these contributions over factors/orbits gives the full actual two peripheral multiplicity matrices. This uses only the standard finite-dimensional *-automorphism classification and the proven Gamma surjectivity ON THE PHYSICAL PERIPHERAL SPECTRUM. It explicitly excludes interpreting an alternating coherent sector as a continuous-depth persistent mode.

## 6. What this closure does and does not settle

The result is an exact positive finite-dimensional algebraic normalization on the real full nonreflection family, including the entire true HS peripheral sector despite potentially unbounded support inverses. It is not a proof that nonreflection pressure equality occurs, that unequal classical half-area configurations belong to one fixed matrix factor in the actual dynamics, or that large-J near-peripheral states obey analogous uniform bounds. For fixed finite I, compactness makes the exact positive peripheral projector finite rank and the adjacent-depth limit well defined. As J increases the number of physically independent half-area choices and required coherent states can grow. A nontrivial limiting geometry theory would require control of near-peripheral modes, their actual Kraus-mismatch and global pressure and the genuine geometry support at that joint scale. The finite-dimensional exact multiplicity constraint supplies a sharper necessary target: many independent half-geometries with truly coherent persistent mixing cannot be supplied by a single scalar normalization or by separate incoherent pressure maxima; their positive corner spaces must fit the integer matrix-factor structure (2). Approximate versions would need uniform bounds on the equilibrium support and Kraus discrepancy; the present proof intentionally does not extend the bounded-factorization argument to arbitrary almost-extremal X.

This is a genuine source-free full gluing structural progress at fixed exterior areas, not a numerical transfer ansatz or a continuum proof. Its physical inputs are the independently verified true 24-cell curved area product family, the whole actual mixed half-amplitude identity and pressure equality criterion, and the exact full reflection-based CP/Perron normalization. Every actual radial label and side tag remains in these operators. No prior nonreflection mismatch is declared solved merely because a finite algebraic description of its possible limiting coherent modes now exists.

Verification: FullGeometryPeripheralAlgebra.lean checks the exact finite matrix-corner rank arithmetic (sum of pair products equals the total rank square and the involution split identity) used in the final classification. full-geometry-peripheral-algebra-replay.py independently replays integer corner counts and period-two split arithmetic. The real infinite HS maximal-support domination, rectangular Douglas factorization, full peripheral boundedness, stationary algebra and finite-dimensional decomposition are the substantive analytical proof here, not inferred from the finite replay.
