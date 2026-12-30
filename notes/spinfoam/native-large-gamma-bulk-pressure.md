[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine fully unmeasured native four-dimensional vacuum phase at sufficiently large real Immirzi parameter

The previous true pressure theorems gave stringent macro-color suppression and a compatible directional column, but did not prove that an arbitrary multidirectional full region's complementary low-spin histories have a nonzero total signed amplitude. There is a rigorous original low-spin phase for sufficiently large absolute real Immirzi parameter. We first prove uniform WHOLE-cube norm convergence to its vacuum rank-one tensor as |gamma|->infinity. An exact small-defect expansion of the original entire four-volume then gives nonvanishing actual vacuum-exterior amplitude uniformly over every finite rectangular mesh, with a lower exponential-volume bound at fixed sufficiently large |gamma| and a sharp joint large-|gamma| per-volume pressure. This does not impose an internal spin cutoff or change the physical face weights. Large |gamma| is deliberately a nonconventional parameter regime, and the vacuum phase is geometrically degenerate. Nothing is inferred about fixed conventional finite gamma near its usual physical value or a nondegenerate classical GR limit.

## 1. The previously proved complete all-h norm cutoffs are uniform in real gamma

Use the original full 24-flag operator with ALL actual h blocks and all original ordinary, radial and compact shape colors. Denote this true native cube operator by T_gamma on its actual lower-to-upper cap Hilbert spaces. Let T_gamma^K retain actual h, ordinary and radial dimensions <=K, with all normal integrations exact. The complete mixed-side estimates and their all-equator consequence imply a uniform-in-real-gamma norm cutoff

    sup_(gamma real) ||T_gamma - T_gamma^K|| <= C K^-nu0,
    sup_(gamma real) ||T_gamma|| <= C,                    (1)

for a fixed nu0>0. We detail why the constants in that prior proof can indeed be chosen uniformly now that gamma is allowed to vary; the fixed-charge Fourier comparison (which did NOT have such a required uniformity) is not used.

The true minimal carrier compression of any real principal-series EPRL transfer has its normalized projective integral with gamma occurring in a unit-modulus phase. The uniform Cartan op envelope phi(r)=r/sinh r, its dimension-free Hilbert-Schmidt bound sinh²r ||T_j(r)||HS²<=C(1+r)², and its true trace bound <=C/sinh²(r/2) for positive j all come from the actual absolute Cartan coefficient/kernel bounds (DimensionFreeCartan, MagneticTransfer and the earlier global-schatten-bound), independent of real gamma. Small j=0 is the exact spherical phi function and small j=1/2 is covered by the same trace bound with an absolute constant. The severe normal cutoff restores complete original K5 ten-spherical-factor tails with these very same phi envelopes. Its radius coefficient is chosen from fixed shell counting/power exponents, not from gamma.

The positive spherical principal-carrier frame bound in global-minimalK-projector and the complementary weight w_sigma frame in weak-spherical-frame-pressure use the exact positive K-type scalar recurrence. Its monotonicity is an exact consequence of positivity and the K-type algebra; nothing in its final bound involves the derivative of gamma or a uniform bound on the individual boost generator matrix element. Their minimum K-type value is directly bounded by the uniform Cartan HS trace with the specified fixed radial weight (the weak-frame proof explicitly states uniformity in real gamma). The Green-frame upgrade similarly has bound C log(2+d_j)/d_j from its exact positive recurrence and the same uniform HS envelope. The differentiations used to establish these recurrences are valid at each finite real gamma separately; their final positive trace bounds and monotonic inequalities are uniform without requiring uniform differentiation constants. The chosen complementary spherical parameter is fixed by the arbitrary small allowed shell exponent, independently of gamma.

All subsequent mixed-side row maps use just these positive frame norms, the genuine SU2 normalized CG isometries, Cartan op/HS/trace estimates and the unchanged actual finite tensor color and tag layout. The middle real spatial decay is from the two ordinary phi endpoint envelopes; all its constants depend only on the chosen frame loss. The sink severe-ball loss is chosen after the fixed normal-cutoff radius, again with no gamma-dependent rate. The physical signed radial history sum is bounded by the true separate norm majorants, whose exact 216 local coefficient inequalities and actual face dimension costs are purely finite arithmetic independent of gamma. Thus the actual all-h shell proof in continuum-eprl-full-box-operator and the weighted AllEquatorMatchingSummability do have uniform constants in REAL gamma. No stationary-phase critical-point/cofinal high-spin approximation is invoked for (1). In particular the same high-h versus low-h cutoff split H>K^(1/2) or H<=K^(1/2) in the full-color proof yields (1), with a fixed arbitrary small loss chosen uniformly. All genuine ordinary color arrays are Hilbert-space direct sums, not independently counted magnetic values.

## 2. Actual nonzero-spin Cartan transfer vanishes at large real |gamma|, and the WHOLE cube becomes the vacuum tensor

For each fixed spin j>0 and fixed nonzero relative normal distance, the genuine minimal-K transfer tends to zero in operator norm as |gamma|->infinity. This follows directly from its exact magnetic beta integral, not from a high-spin asymptotic or just an oscillatory phase schematic.

Use n=2j and the actual midpoint Cartan chart of magneticTransfer in MagneticTransfer.lean and weight in SymmetricCartanKernel.lean. For a fixed Cartan parameter r>0 put A=exp(r), B=exp(-r). Its genuine magnetic diagonal at magnetic index k=0,...,n has, in the normalized minimal-K convention, the form

    (n+1) binom(n,k) integral_0^infty
        t^k [(A+Bt)(B+At)]^(-1-n/2)
        exp[i gamma(n/2) log((A+Bt)/(B+At))] dt.

Any already normalized common unit orientation phase is immaterial. In this exact expression the real positive weight is independent of gamma and is integrable: at zero it is O(t^k), at infinity O(t^(k-n-2)) with k<=n. Let u(t)=log[(A+Bt)/(B+At)]. Its derivative is

    u'(t) = (B²-A²)/[(A+Bt)(B+At)],

strictly negative for r>0 and t>0. Its endpoints are 2r and -2r. Thus the exact change of variable to u pushes the integrable weight into an L^1 density on (-2r,2r), extended by zero elsewhere. Since n>0, gamma*n/2 tends to infinity in modulus, and the ordinary Riemann-Lebesgue lemma gives the genuine diagonal entry tending to zero. Every finite magnetic weight has the same conclusion, hence the finite spin transfer has norm tending to zero. Actual left/right compact rotations in the Cartan decomposition are unitary on its finite spin-j space and do not change that norm. At r=0 the transfer is the identity, but this isolated relative normal coincidence has measure zero in the group-integrated vertices. Spin zero is the genuinely gamma-independent spherical principal-series coefficient phi; its n=0 phase is exactly zero. This proof works for either sign of real gamma.

Fix now finite physical spins and normalized compact tags at an actual 4-simplex. At its vertex with gauge removed the magnetic tensor contraction is a finite sum of products of ten genuine compressed transfers. If one incident physical spin is nonzero, that edge's two relative normals coincide only on a measure-zero subset of the true integration domain (also when one endpoint is the fixed gauge root). Its compressed transfer therefore tends to zero at almost every normal configuration. The remaining fixed-spin tensor factors are dominated by the genuine integrable ten-phi K5 envelope, independent of real gamma. Finite magnetic/tag contractions only introduce constants depending on these fixed labels. Dominated convergence shows the actual complete local vertex tensor entry tends to zero for any such nonzero incident spin. If all ten spins are zero its actual vertex value is the positive finite spherical integral v0, independent of gamma. This is the true normalized real vacuum vertex; the compact invariant at each node is the canonical unit vacuum vector and every physical dimension weight is one. All original vacuum convention phases are trivial.

For a finitely cut off actual cube operator T_gamma^K there are finitely many true h, ordinary and radial labels and all genuine finite-dimensional shape spaces. Any spin history having a nonzero actual color anywhere has some incident nonzero vertex spin, so its fully integrated coefficient tends to zero by the preceding limit; other factors remain bounded. Therefore in its actual finite-rank physical cap coordinates T_gamma^K tends to the vacuum-only rank-one map

    V = upsilon P_vac,      upsilon=v0^24>0,

where P_vac=|Omega_out><Omega_in| for the canonical true all-zero lower/upper cap configurations. The notation is an operator between the corresponding real cut Hilbert spaces (it is a projector under their usual vacuum identification). The surviving history has every actual h, ordinary and radial spin zero, and no composite spectator factors. This is evaluation of the finite matrix after every true normal integration, not a limit obtained by fixing a regulator in the actual dynamics.

Now use (1) to remove the cutoff in operator norm uniformly BEFORE or after taking the large gamma limit. For arbitrary eps, choose K to make the two complete omitted shell errors small independently of real gamma; then take |gamma| sufficiently large for the finite matrix comparison. This proves on the entire actual full-color cube transfer, including every h block,

    || T_gamma/upsilon - P_vac || =: e_gamma ->0
                               as |gamma|->infinity.       (2)

It is essential that (2) is a whole operator norm limit, not merely a scalar vacuum amplitude, because it now controls arbitrary defect histories of a genuine large region. No physical spin/radial cutoff remains. We have not optimized a rate in gamma, and the threshold below need not be near a conventional physical Immirzi value.

## 3. Exact true physical defect-component factorization in the full four-dimensional region

Let Lambda be the N actual primitive cubes of a genuine finite rectangular native four-box, and choose the normalized physical vacuum on its entire initial and final exterior cuts. The standard real cut composition represents the original full signed amplitude, with actual ordinary color creation/destruction sqrt(d), in-cube radial d and genuine normalized identity sewings. This includes every unconstrained intermediate h, ordinary and radial spin and every shape tag.

For each local cube use the exact original operator decomposition

    T_gamma = upsilon (P_vac + Delta_gamma),
    ||Delta_gamma|| = e_gamma.

At a given actual cube those two maps have the same true input/output cap Hilbert spaces and the same physical spectator gluing. P_vac fixes every local boundary triangle color (including the conserved h on that cube), every local input/output tag, to the unique normalized zero-spin configuration, with coefficient one after the common scalar upsilon. Delta_gamma is just the difference of the entire original T/upsilon and this rank-one operator; it contains all the original remaining signed amplitudes, including internal nonzero histories with vacuum local boundaries. It is not claimed positive and no restriction is imposed on its intermediate histories.

Expand the actual N-fold multilinear composition over the set S subset Lambda of cubes using Delta instead of P_vac. This is a finite distributive expansion of actual bounded operators; all original internal amplitudes in each Delta are already fully summed in the weighted absolutely grouped definition. Thus the normalized true vacuum-to-vacuum scalar is exactly

    Z_Lambda = upsilon^-N <Omega_final,U_gamma Omega_initial>
             = sum_(S subset Lambda) A(S),

where A(S) is the complete physical contraction with Delta at S and P_vac elsewhere.

Use the conservative native interaction graph of primitive cubes: two distinct base indices are adjacent if their closures meet (Chebyshev distance one), even if they meet only in a vertex. Its maximum degree D is at most 3^4-1=80. If two cubes share any actual physical triangle, tetrahedral tag, or lower/upper persistent color, their closures meet and they are adjacent here. In particular a physically persistent spin cannot secretly correlate two components not adjacent in this conservative graph: it is the SAME genuine physical triangle with occurrences only in cubes containing that triangle. Actual compact tetra identity sewings have the corresponding property.

For a set S, split it into graph-connected components P. Two different components share no physical triangle or compact tag. All other local cubes are vacuum maps: at any face or tetra they touch, the physical labels are fixed to zero and the true compact invariant space is uniquely the vacuum line. They do not sum over an independent spin/magnetic/shape degree of freedom that could couple the components. Any true spectator color persists only until its own actual cube occurrence; if it links two defect cubes those cubes contain that same triangle, hence would be in the same component. Labels touched by vacuum cubes are fixed at their unique zero value, and no physical face is untouched by every local cube of the region. All original face half weights of these vacuum labels are one. The external vacuum is also the product of those genuine normalized vacuum tag lines, with exact same-label compatibility. Therefore the actual tensor contraction factorizes:

    A(S)=prod_(connected components P of S) z(P).

Here z(P) is the actual normalized scalar of the same region with Delta precisely on P and all other cube maps P_vac, with vacuum exterior and its physical shared-face identities. Equivalently it is the same actual connected defect-cluster amplitude with its vacuum boundary data from the neighboring P_vac cubes; no arbitrary independent color factor has been discarded. This definition is usable even if P is not itself a monotone region, because it is evaluated on the known full true cut order with all other cubes vacuum. The bound on each local glued Delta is unchanged by the true spectator identities and equality/copy maps of norm one. Thus

    |z(P)|<=e_gamma^|P|.                                  (3)

This follows directly by the product of actual operator norms in that full chronological contraction, with each P_vac of norm one and unit initial/final vacuum states. Factorization can if desired first be checked with finite spin-supported local tensors, where it is literal independent physical tensor indices, then extended by the uniform full-color cutoff and operator norm products. The actual vacuum projectors touch every local face; no uncontracted spectator loop produces an extra dimension factor. The original standard Lorentzian spin-real normalization makes these vacuum amplitudes real (the bound itself works for complex phases as well).

These facts put the genuine complete full box vacuum amplitude in the following exact finite polymer form:

    Z_Lambda = sum_(families of pairwise nonadjacent
                         connected nonempty subsets P)
                         prod_P z(P).

The interaction graph choice is conservative: it may put two zero-coupling components in the same cluster, but distinct graph components always genuinely factor, which is the only property required. No statistical randomness of defect signs or independent probability assumptions are invoked.

## 4. Elementary noncancellation estimate valid at fixed sufficiently large |gamma| and every N

We prove directly a small-activity nonzero bound; no unproved polymer expansion formula is needed. For any W subset Lambda define Z(W) by the same activities but only polymers P inside W, with the same nonadjacency condition; Z(empty)=1. These are finite combinatorial polynomials in the already defined genuine physical activities. In particular Z(Lambda) is the actual full normalized amplitude; smaller W are just polynomials used in the induction, need not be separate geometric regions. For any v in W, grouping by whether a polymer contains v gives the exact recurrence

    Z(W) = Z(W-v)
             + sum_(connected P subset W, v in P)
                         z(P) Z(W-N[P]),

where N[P] is its closed neighborhood in W. The remaining compatible clusters lie precisely outside N[P]. This is an exact combinatorial identity from the allowed components.

Let e=e_gamma and u=e 2^(D+1). Choose |gamma| sufficiently large by (2) that D² u<=1/2 and 2u<=1/2 (D=80 is fixed independently of all lattice extents). We claim by induction over |W| that every Z(W) is nonzero and for each v in W

    | Z(W)/Z(W-v) - 1 | <= 2u.                          (4)

For the induction step all the smaller subsets in the recurrence are nonzero. Remove the remaining vertices of N[P] one at a time from W-v. By the smaller-set ratio lower modulus 1-2u>=1/2, the resulting quotient satisfies

    |Z(W-N[P])/Z(W-v)| <= 2^|N[P]-{v}|
                                  <= 2^((D+1)|P|).

The number of connected k-vertex subsets containing a specified v in a degree-at-most-D graph is at most D^(2(k-1)): choose deterministically a spanning tree of each such set and its ordered depth-first walk from v of length 2(k-1). The walk's visited vertex set recovers P, giving an injection into walks (and a conservative finite maximum-degree bound). For k=1 the count is one. Therefore the total deviation in the recurrence is bounded by

    sum_(k>=1) D^(2(k-1)) e^k 2^((D+1)k)
       = u/(1-D²u) <= 2u.

This proves (4), and its modulus lower bound implies Z(W) nonzero, closing the induction. Telescoping these exact ratios over all N vertices now yields

    (1-2u)^N <= |Z_Lambda| <= (1+2u)^N.                   (5)

For the actual spin-real scalar the ratios are real and within a disk of radius <1 about one, hence positive: the complete normalized original vacuum scalar is strictly positive, not just nonzero in modulus. This uniform result is valid at any fixed real gamma sufficiently large in modulus, for EVERY native rectangular region including noncollapsed multidirectional refinement of arbitrary size. All original h, radial, ordinary and shape histories remain summed; the proof bounds their possible cancellations, rather than inferring a lower from the selected all-zero history. The constants D,u are independent of N.

The actual whole operator additionally obeys ||T_gamma/upsilon||<=1+e locally from (2), hence ||U_gamma||<=upsilon^N (1+e)^N by real physical cut composition. Combining this with the true vacuum scalar lower gives the genuine multidirectional full-operator pressure bracket

    upsilon(1-2u) <= ||U_gamma||^(1/N)
                        <= upsilon(1+e).                 (6)

The actual exterior-normalized vacuum amplitude itself has the corresponding positive lower (5) times upsilon^N. This is an actual unmeasured four-dimensional low-color phase at sufficiently large |gamma|, not a macroscopic-equator or matching-sector projection. It is stronger than a lower on a selected vacuum spin history. It does not require a rate of approach between |gamma| and N to obtain a uniform exponential-volume lower.

In particular along ANY sequence with |gamma|->infinity and N growing (even arbitrarily rapidly), (6) yields

    (1/N) log ||U_gamma|| -> log upsilon,

and the same per-volume limit for the actual positive vacuum-exterior scalar. For large fixed gamma the uniform bracket remains valid; it does not claim a particular exact thermodynamic free energy at each such fixed value. A vanishing absolute amplitude is not asserted absent normalization (upsilon itself depends on the prescribed Haar conventions). The per-cell statement uses those original fixed conventions.

These results are a genuinely constructive bulk complement to the earlier macro-color pressure-loss theorems. They do NOT imply that the full conventional-gamma vacuum amplitude is nonzero, that the usual finite-gamma large-spin/high-pressure semiclassical sectors become this vacuum phase, or that the spin-foam model recovers nondegenerate gravitational spacetime. Indeed the limiting all-zero cap geometry is degenerate with zero geometric spin areas and volumes. We also do not treat the signed defect expansions as probability distributions of measured colors or infer a local expectation from counting defect clusters. The large real Immirzi limit is a mathematically controlled original-model regime, not a proposed conventional physical renormalization prescription.

## 5. Thermodynamic vacuum-exterior pressure exists at fixed sufficiently large real gamma; uniform true marked face insertion

The defect activities have the required locality to compare different rectangular vacuum regions. If a fixed connected set P of primitive cubes is embedded in a larger region with vacuum maps outside it, any physical triangle or tetrahedron on its defect boundary is fixed to the corresponding vacuum label by those outside maps. If the same P meets the outer boundary of a smaller region, the true exterior state fixes exactly those same spin/tag labels to vacuum. All physical dimension factors on those boundary values are one, including the face creation/destruction convention, and every genuinely interior defect face is already weighted by its actual local occurrences. Thus z(P) depends just on the translated local cube tensors and the shape of P with its vacuum boundary labels, not on the amount of surrounding vacuum region. This follows directly by the same physical index factorization as in section 3. Native cubes and their actual slot orientations are translation invariant, so these activities are exactly translation invariant throughout the primitive lattice.

Since the same small-activity induction gives (4) on every subset W, let b_gamma=-log(1-2u)>0 with u=e 2^(D+1), after choosing the strictly small regime 2u<1. Ratios in (4) are real positive; consequently deleting any vertex changes log Z(W) by at most b_gamma. In a large rectangular native box with all four primitive side counts growing, tile as many disjoint blocks of L^4 cubes as possible, leaving a one-cube gap between blocks in every coordinate (period L+1). Let W be their union, q their number and N the full cube count. Different blocks are nonadjacent even in the conservative Chebyshev interaction graph, hence Z(W) is exactly Z_(L^4)^q by the same polymer factorization and translation invariance. Deleting the remaining cubes gives

    |log Z_Lambda - q log Z_(L^4)| <= b_gamma (N-q L^4).

Write a_L=L^-4 log Z_(L^4), so |a_L|<=b_gamma. Dividing by N then gives

    |N^-1 log Z_Lambda - a_L|
                      <= 2 b_gamma (1-q L^4/N).

For fixed L, the covered volume fraction tends to (L/(L+1))^4 as all four side counts grow. Letting L grow makes the right-hand side arbitrarily small; the limsup and liminf coincide, including along arbitrary aspect ratios with each primitive side count tending to infinity. Thus at every fixed sufficiently large |gamma| there is an actual thermodynamic vacuum-exterior full-amplitude per-cube pressure

    f_vac(gamma) = log upsilon + lim_(Lambda growing in all four axes)
                                      (1/N) log Z_Lambda,
    |f_vac(gamma)-log upsilon| <= b_gamma,

and f_vac(gamma)->log upsilon in the large-|gamma| limit. This is the full signed scalar summed over all original interior histories with true vacuum exterior; no regulator-dependent weighting has been optimized. It need not equal the unrestricted whole operator's exact thermodynamic norm pressure at a given finite gamma.

There is a further direct local probe of the low-spin character of this actual unmeasured phase, not just nonvanishing of its scalar. At a genuine physical triangle f in the region, consider the original amplitude contribution Z_f where that triangle's label is a nonzero spin, with all other actual histories unrestricted. This marked contribution is legitimate by the same absolute grouped norm sum; it is an insertion in a signed scalar, not a probability event. If f is an ordinary or equator face of a cube, restricting its true physical label to nonzero is an orthogonal input/output color projection. It annihilates that cube's P_vac term, and restricts Delta by operators of norm one, so its genuine modified local norm is <=e_gamma. If f is an in-cube body-diagonal radial face, its nonzero restriction is taken BEFORE the actual signed radial sum. The same uniform positive shell cutoff proof of (1) applies to that restricted operator since it was an upper on radial-history norm sums, not just the signed total. In each finite cutoff the restriction has no zero-spin complete history and the exact large-|gamma| convergence of section 2 makes its whole finite matrix vanish. Hence the full normalized restricted radial operator norm also tends to zero, uniformly over the fourteen possible physical radial faces. Define e_gamma^* as the maximum of e_gamma and these finitely many full restricted-radial norms; e_gamma^*->0. We may decrease the large-|gamma| threshold so u^*=e_gamma^*2^(D+1) obeys the same strict inequalities, and all the preceding ratio bounds remain valid with u^* replacing u.

Every cube containing f in its actual boundary must be a defect in the marked expansion; for a body-diagonal radial face its sole containing primitive cube uses the just-defined marked defect instead. These cubes form one connected subset of the conservative interaction graph because they contain the SAME physical triangle. Thus the marked cluster P in a compatible polymer family must contain them all. The rest of each history expansion factors exactly as before into z of its unmarked components. The modified cluster scalar z_f(P) is bounded in modulus by (e_gamma^*)^|P| via the actual local operator products with the marked projections or the genuine restricted-radial map. Fix one cube v containing f. Grouping by the unique connected marked component gives the exact expression

    Z_f = sum_(connected P containing all cubes incident on f)
                                z_f(P) Z(Lambda-N[P]).

If the exterior data already force f vacuum, this marked contribution is simply zero. For an internal physical f use the uniform ratio bound (4) with u^* to remove at most |N[P]| vertices directly from Lambda; hence |Z(Lambda-N[P])/Z(Lambda)|<=2^((D+1)|P|). The same connected-set count then gives

    | Z_f / Z_Lambda | <= sum_(k>=1) D^(2(k-1)) (u^*)^k
                          <= 2u^*.

This bound is UNIFORM over every mesh size, every physical face and every fixed sufficiently large real |gamma|. It proves suppression of a genuine marked nonzero-spin signed amplitude relative to the actual complete nonzero vacuum-exterior amplitude, with no fixed-volume denominator or guessed normalization. It is a statement about amplitude ratios, not a classical probability of nonzero area, a reduced positive density matrix, or a claim of actual individual-history signs. All other physical histories remain fully unmeasured. Together with the full per-volume pressure existence it makes the vacuum character of this genuine large-|gamma| bulk regime operational in the original spin variables, while leaving conventional finite gamma and nondegenerate metric dynamics open.


There are also two genuinely pressure-relative high-spin tail consequences in this same fixed-large-|gamma| vacuum-exterior regime. The uniform original all-equator weighted shell proof gives a positive p>0 (for example the proved small p=1/27648 is sufficient) such that the sum over all physical h values and all genuine ordinary-color/radial shell-history norm majorants for one cube is bounded by C, and the part in which any actual local dimension is >=K is bounded by C K^-p. This is the earlier inserted positive product/magnitude moment, now uniform real gamma by section 1; it is a bound on sums of actual operator-norm majorants, not just the signed full transfer norm. A restriction to one marked high triangle within those bins obeys the same upper. For an internal radial face it is obtained by the actual selected radial-history sub-sum as before.

In the previous marked-cluster argument, require d_f>=K>1 rather than merely spin nonzero. At a chosen cube v actually containing f, its normalized marked defect operator then has norm <=C K^-p instead of e_gamma^*. On all remaining cubes of its connected component P use e_gamma^*. The original cluster compatibility and ratio induction are unchanged. Thus for the true signed marked high-color scalar,

    |Z_{f,d>=K}/Z_Lambda|
          <= C K^-p sum_(k>=1) D^(2(k-1)) (e_gamma^*)^(k-1)
                                             2^((D+1)k)
          <= C_gamma K^-p.

In this geometric series there is just ONE marked-cube factor C K^-p, so no division by a possibly vanishing e_gamma^* is needed. It is uniform in the entire volume and location of f, at any fixed sufficiently large real |gamma|. As above an exterior-vacuum face cannot contribute. This is a true signed amplitude tail relative to the proven actual full vacuum-exterior amplitude, not a probability bound or an estimate divided by a nominal local high-spin scale.

More globally let Z_(q,K) denote the actual vacuum-exterior amplitude contribution of physical spin histories with at least q DISTINCT physical triangles of dimension >=K, anywhere in the N-cube region. Take K=2^k for clarity, so each actual ordinary-color/radial dyadic bin determines its high/low status exactly; h labels are kept at their actual values in the shell majorants. For a fixed list of these true local shell choices across the cube updates, the actual physical common-label maps either kill an incompatible list, or every shared triangle has a common spin status. The count q is therefore determined without separately summing the ordinary color values already carried in their Hilbert-space maps. This lets us use the positive grouped operator-norm majorants directly on the selected lists, rather than trying to bound an arbitrary signed subset by the norm of a larger signed sum. General K can be handled by splitting each crossing bin into its two actual color projections (and the actual corresponding radial-history sub-bins); the bounded finite additional splitting per cube is absorbed in a fixed constant.

Each real primitive cube contains only 24 h, 36 lower ordinary, 36 upper ordinary and 14 in-cube radial triangles, a total of 110 distinct physical triangular faces. Consequently q distinct high triangles must touch at least q/110 cubes with some high local color. For each prescribed subset S of such cubes the independent positive local majorant sums cost <=C K^-p at its cubes and <=C elsewhere; this continues to upper bound the true composed subset with its physical shared labels, since retaining compatibility can only reduce that positive norm upper. Sum over the at most 2^N choices of S with |S|>=q/110. This proves for the actual high-color subset, still with every other history unconstrained and original weights,

    |Z_(q,K)| <= C0^N K^(-p q/110)

in the same upsilon^N-normalized convention (absorb the fixed powers of upsilon into C0). Dividing by the independently established actual full nonzero vacuum scalar from (5) gives

    |Z_(q,K)/Z_Lambda| <= C_gamma^N K^(-p q/110).

Hence any sector with a fixed positive density q/N of arbitrarily large physical spins is strictly suppressed relative to the ACTUAL full vacuum-exterior amplitude at fixed sufficiently large real |gamma|, in every joint K,N->infinity regime. This includes macroscopic h or complete macro-color history sectors compatible with the vacuum boundary, while allowing the full unrestricted complementary amplitude. This last statement uses an absolute sum of original grouped physical operator norms for the chosen lists, not an assertion about an arbitrary reordering of uncontracted magnetic histories, nor about the signs or dominance of individual terms. It is not a probability distribution over measured geometries and does not compare a high-exterior metric state with a different vacuum-exterior state. Its denominator and parameter regime are precisely the actual nonzero vacuum scalar just proved.

## 6. The whole arbitrary-exterior thermodynamic operator pressure is the same vacuum pressure, at fixed large real gamma

The positive vacuum scalar above also controls the true unrestricted exterior Hilbert-space operator in the volume free-energy limit. This is a stronger conclusion than the preliminary local product upper in (6). It follows because all extra arbitrary-exterior defect components must meet the actual finite-region boundary, whereas the disconnected interior clusters are still the same scalar activities.

Let Bdy be the set of primitive cubes in the rectangular region touching any of its outer coordinate planes. This is a conservative set containing every primitive cube that can touch a true exterior triangle or tetrahedral tag of the physical lower/upper cut. All its other cubes are strictly interior. Expand the actual normalized whole operator upsilon^-N U_gamma in P_vac+Delta as before, now WITHOUT setting either exterior input or output to vacuum. Split the graph-connected defect components of each term into those meeting Bdy and the remaining interior components. A defect component avoiding Bdy has no actual exterior indices, and shares no physical color or tag with any other component. At all its other boundary occurrences the true vacuum projectors fix the physical labels to zero. Thus its contraction is exactly the SAME scalar z(P) earlier defined with vacuum exterior. This scalar factorization is valid even for arbitrary entangled exterior states: the interior component has no shared exterior register and all physical intercomponent contractions have been forced to the unique vacuum lines. No assumption of tensor-product exterior vectors is used.

For a fixed family F of pairwise nonadjacent genuine connected defect components each meeting Bdy, let W_F denote the actual normalized exterior operator with defects precisely on those components and vacuum maps elsewhere. Its norm is bounded by e^sum_(P in F)|P| using the genuine full chronological cut product as before. All remaining compatible defect components must avoid every boundary cube and the closed neighborhoods of F. Therefore the exact sum over them factors as the scalar polymer polynomial Z(W), with

    W = Lambda \ (Bdy union union_(P in F) N[P]).

Here Z(W) is the same finite polynomial on the indicated possibly punctured cube set, not a new geometric spin-foam region. Our elementary ratio induction was for arbitrary subsets, so it applies to this W with all holes, regardless of shape. The exact whole operator expansion is thus

    upsilon^-N U_gamma = sum_F W_F Z(Lambda \ (Bdy union N[F])).

To verify the equality, for every actual defect subset decompose into its unique connected components. Its boundary-meeting components give F, its remaining components are inside that W and pairwise nonadjacent. Conversely any such choices give the original defect subset with the same physical operator contraction; the scalar factorization just proved identifies each grouped term. The formula is valid with the original operator norm definition via the finite distributive expansion and uniform actual cutoff if desired. There is no claim that two distinct boundary clusters act on independent exterior Hilbert states, which is unnecessary for the norm bound.

For the fixed small-activity regime write b_gamma=-log(1-2u) as before. The genuine ratio bound (4), applied by deleting arbitrary vertices, implies

    |Z(W)|/Z(Lambda) <= exp(b_gamma |Lambda-W|).

Here Z(Lambda)>0 in the established real vacuum phase convention. Since |Lambda-W|<=|Bdy|+(D+1)sum_(P in F)|P|, each term divided by that actual scalar has norm bounded by

    exp(b_gamma |Bdy|) prod_(P in F) [e exp((D+1)b_gamma)]^|P|.

Because 1-2u>=1/2 the factor in brackets is at most u=e 2^(D+1). Sum every family of the boundary-touching connected polymers, even allowing incompatible simultaneous components in this POSITIVE upper:

    sum_F prod_(P in F) u^|P|
          <= prod_(P connected, P intersects Bdy) (1+u^|P|)
          <= exp(sum_(P connected, P intersects Bdy) u^|P|)
          <= exp(2u |Bdy|).

The last bound uses a union count from each boundary vertex and the same D^(2(k-1)) connected-set estimate with D²u<=1/2. Combining these observations gives the exact whole-operator comparison to the genuine positive vacuum-exterior scalar B_vac=upsilon^N Z(Lambda):

    1 <= ||U_gamma||/B_vac
          <= exp[(b_gamma+2u)|Bdy|].                       (7)

The lower is just the actual unit vacuum exterior matrix element. The upper includes ALL external colors, tags, entangled states and every true unmeasured interior history, and it compares directly with the full nonzero original amplitude, not a selected local pressure product. The boundary-volume exponential correction is an actual sum over boundary-connected defect histories; there is no assumed identical exterior pressure for two unrelated boundary states.

When every rectangular side count tends to infinity, |Bdy|/N ->0. The vacuum amplitude thermodynamic pressure from section 5 and (7) therefore give, for every fixed sufficiently large real |gamma|,

    lim_(all primitive side counts growing)
          N^-1 log ||U_gamma|| = f_vac(gamma).

This is the actual WHOLE unrestricted exterior operator-norm thermodynamic pressure in this rigorously controlled degenerate large-Immirzi bulk regime. In particular it not only has a positive lower but its volume exponential rate is exactly that of the true vacuum exterior scalar, with at most the proven surface correction for optimizing arbitrary exterior quantum states. The result remains within the large-|gamma| regime, uses the original amplitude and face normalization, and does not extrapolate to conventional fixed finite gamma or a classical nondegenerate continuum. We have not claimed all exterior states independently have that pressure or derived a positive probability measure on the original signed spin histories.

## Verification boundary

NativeLargeGammaBulkPressure.lean checks the actual Cartan phase monotonic numerator and elementary nonzero polymer-ratio arithmetic. The uniform real-gamma whole norm bound reuses the explicitly uniform original absolute Cartan/spherical/Green frame estimates, full mixed color maps and actual dyadic all-h restoration; fixed finite-color oscillatory convergence uses the true magneticTransfer integral and ordinary dominated/Riemann-Lebesgue facts. The connected defect factorization uses actual physical cube face identity and vacuum restrictions, not a model on independently duplicated persistent spins. The noncancellation induction and joint volume-pressure limit are analytical deductions as given. No infinite-dimensional integration theorem or actual conventionally normalized continuum is assumed formalized by the finite Lean leaf.