[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Consequences of the unconditional regular macro output estimate: principal-complement tradeoff and genuine long-depth return through the complement

In spoke-coherent-cap-pressure.md we established for the ORIGINAL fixed-h full transfer normalized by its own actual pressure rho_h (matched growing-h family) a true regular macro outgoing coherent POVM effect L with

    0 <= L <= I,
    ||L^(1/2) S X|| <= epsilon_J := C J^-1 polylog J -> 0,

where S=T_h/rho_h is the ACTUAL whole self-adjoint contraction including all ordinary spin/tag/radial/normal data, and X is any one true fixed normalized LS product source in the indicated uniformly regular compact intrinsic macro patch. Both input and possible regular output tetra tags are the actual compact invariant coherent preparations; the event includes all its macro output color lists and uniform regular shape outcomes, not only a few selected globally matched geometries. The scalar proof used the true matching-sector lower rho_h>=cJ^-48, and does not require knowing the actual full rho_h asymptotic. L is a coherent readout EFFECT, not a Hilbert orthogonal projection onto a regular geometry subspace. Its complement includes microscopic colors, degenerate/nonuniformly regular intrinsic states and any other excluded outcome. No intermediate effect occurs in the original physical S^k.

Here we derive actual near-principal overlap constraints and an unconditional long-band structural consequence: ANY order-one true cross response from one such regular source to another such regular target at an arbitrary depth must have substantial coherent amplitude supported in the complement after the first and before the last layer. This follows just from the established physical outgoing estimate and the exact unchanged self-adjoint contraction; no unknown spectral gap is required.

## 1. The actual input coherent ray itself has near-unit probability in the corresponding regular event

If the chosen source patch lies in the interior of the regular event (choose a slightly larger uniform nondegenerate compact regular neighborhood for the event if needed), its true coherent POVM effect at the same color satisfies

    <X,L X> >= 1-C exp(-cJ).

Here the actual fixed source color list is macro and among the regular event's included color lists. At a single true source tetra with ordinary normalized coherent product I=P_inv v/||P_inv v||, the raw spin-coherent sphere resolution gives probability density proportional to product of the actual spin dimensions times |<raw z,I>|². The actual compact invariant projector is compact group Haar average, so

    |<raw z,I>| <= ||P_inv v||^-1 integral_SU2 prod_i
                                |<z_i,U(k) v_i>| dk.

Each true coherent spin overlap is the actual 2j_i power of its spin-half ray overlap. Its modulus squared is the corresponding power of (1+n_z dot k n_i)/2. All four j_i are macro; outside a fixed small orbit tube of the original four distinct regular closed normals, at least one of these angles is uniformly bounded away from zero for EVERY common compact k. Thus the probability density there is exponentially suppressed, including after integration and the polynomial normalization cost ||P_inv v||^-1=O(J^3/4) and the four actual spin dimension measure factors. In the small orbit tube the genuine closed-ray gauge representative of the measured raw tuple exists and stays within a slightly larger regular patch: the actual closure moment map derivative is invertible on the noncompact positive-boost directions for a strict regular tetra (sum of the positive transverse face-direction covariance projections has a positive least eigenvalue), so apply the polynomial/analytic moment-map local implicit function argument of quantitative-regge-local-coherent-frame.md. A common compact rotation does not affect intrinsic regularity. This is the same pushforward of the true invariant-compressed coherent measure used to define L, not a second observation. The rare raw tuples that do not belong to the regular tube have negligible probability irrespective of how their closed representative is chosen. Tensor over the 24 source tetra tags gives the stated global estimate, since the actual input is their normalized product at its one fixed color list. No new target shape matching condition is used.

Thus for these actual rays one has both unit regular-readout concentration of the input and vanishing regular-readout weight of the normalized one-band output. This is stronger than merely bounding a specified target scalar.

## 2. Actual positive near-principal occupation cannot be wholly regular

Let E_q be the actual full orthogonal spectral projection onto |lambda(S)|>=q, 0<q<=1 (or onto lambda>=q for a positive-only test). Define eta=||E_q X||. If eta=0 there is nothing to prove. Otherwise put

    Z = (S|_(ran E_q))^-1 E_q X.

This inverse is well defined on that very spectral window, bounded by 1/q there; no inverse on the full compact transfer or across zero is invoked. In particular ||Z||<=eta/q. Since S is self-adjoint and E_q reduces it, the actual full Hilbert pairing gives

    eta² = <Z,S X>.

Split the TRUE Hilbert inner product using the exact complementary event square roots L^(1/2),(I-L)^(1/2). Their Gram sum is I, even though L is not a projection:

    |<Z,S X>| <= ||L^(1/2) Z|| ||L^(1/2) S X||
                   + ||(I-L)^(1/2) Z|| ||(I-L)^(1/2) S X||.

The output whole norm is <=1 (S is the genuine pressure-normalized contraction), the first regular output factor is <=epsilon_J. Dividing by ||Z|| and using eta²/||Z||>=q eta proves for this PARTICULAR actual unit inverse spectral component

    ||(I-L)^(1/2) Z/||Z|||| >= (q eta-epsilon_J)_+.            (1)

Thus any nonvanishing projection of a regular prepared input into the positive (or absolute) near-principal spectrum forces a definite complement component of an actual near-principal vector. Equivalently let delta_q=||(I-L)^(1/2) E_q|| in the true full Hilbert space. Then directly

    ||E_q X|| <= (epsilon_J+delta_q)/q.                      (2)

If one supposes a true whole near-principal subspace to be almost entirely in the regular macro event (delta_q tending to zero), its actual overlap with EVERY such individual regular input must tend to zero at each fixed q. If instead a particular regular input has substantial near-principal overlap, that subspace cannot be wholly regular. This is an exact conditional dichotomy about the actual source-free spectral projector and actual physical output effect; it is not an inference that this overlap must be nonzero or must vanish in every possible pressure scaling.

For the actual E_+ at +1, Z=E_+ X and (1) applies to the normalized actual principal component itself. If the regular source X is one of the true positive mirrored half-Hilbert-Schmidt rays, E_+ is the genuine CP limit of adjacent powers, so a nonzero E_+ X is a positive actual Perron operator as well; its complement mass is bounded below by (eta-epsilon_J)_+². The same Hilbert inequality holds for arbitrary physically admissible non-mirror regular cap rays without invoking that positivity.

There is also a separate unconditional upper on positive near-top occupation of any such regular ray from its actual single-step self amplitude. The complete bilateral regular endpoint estimate of spoke-coherent-cap-pressure.md, with Y=X, gives |<X,SX>|<=C J^-31 polylog at the actual matched pressure. By the pointwise scalar spectral inequality on [-1,1],

    1_(lambda>=q) <= (1+lambda)/(1+q),

the actual positive near-spectrum projection satisfies

    ||1_(S>=q) X||² <= (1+<X,S X>)/(1+q)
                     <= (1+C J^-31 polylog)/(1+q).

In particular at +1 or any q tending to one its weight is at most 1/2+o(1). This does not force weight zero: an abstract CP period-two behavior could have positive and negative peripheral contributions cancel in the signed one-step self amplitude. No positivity of the Hilbert spectrum is assumed. Combined with the input regular concentration of section 1, it also follows directly for any scalar lambda of modulus >=q that

    ||(S-lambda)X|| >= ||L^(1/2)(S-lambda)X||
                    >= |lambda| ||L^(1/2) X||-epsilon_J
                    >= q-o(1).

So such an individual prepared regular coherent ray cannot itself be an asymptotically accurate unit high-peripheral eigenvector of the true single-band normalized operator. Neither this statement nor (1)-(2) excludes a nonzero partial spectral overlap or a superposition of many different regular rays in an actual eigenstate. The true fixed-sector pressure exponent and complete principal-geometry weight remain separate unresolved quantities.

## 3. Actual arbitrary-depth regular response must involve genuine complementary intermediate components

Fix any two regular sources/targets X,Y in the same actual fixed h sector to which the complete outgoing regular estimate applies (both use the same event L, possibly a common sufficiently large uniform patch as above). The original self-adjoint normalized map gives for every integer k>=2,

    <Y,S^k X> = <S Y, S^(k-2) S X>.

Let Q=I-L; it is an effect and need not be a projection. The exact difference between this genuine unmeasured response and the following complementary-component expression is

    <SY,S^(k-2)SX> - <Q SY,S^(k-2) Q SX>
       = <L SY,S^(k-2) SX> + <Q SY,S^(k-2) L SX>.

The norm of L times the original output is bounded by its square-root effect norm, since 0<=L<=I. All actual S powers are contractions throughout the same complete label and tag Hilbert space, and Q is also a contraction. Thus independently of k and without a spectral-gap assumption we obtain

    |<Y,S^k X> - <(I-L) SY, S^(k-2)(I-L) SX>|
       <= 2 epsilon_J.                                      (3)

This is an exact approximation of the actual whole cross response by coherent complementary components after the first and before the last step. The middle variable S^(k-2) is STILL the completely unmeasured original power, not (Q S Q)^(k-2). Equation (3) is not a proposed transfer, a conditional probability, or an insertion of an intermediate physical measurement into the original answer; it is a bound on the original full overlap using two algebraically decomposed vectors. If a long unmeasured regular-to-regular response remains of order one as J grows, it can arise only from these complementary components to leading order. In particular both ||(I-L) SX|| and ||(I-L) SY|| must then have order-one lower bounds. This is a concrete unconditional necessity of nonregular-output sectors at the earliest/latest neighboring layers of such a possible macroscopic history. It leaves open genuine coherent return after those sectors, and does not decide the intermediate spectrum by sequential geometry tests.

## 4. Verification and scope

RegularMacroComplement.lean formalizes the exact finite Hilbert pairing split using Gram square-root complements and the scalar near-principal complement bound. The underlying original physical source/regular effect estimate and positive spectral Cauchy are proven analytically as above. This adds a true full-depth and principal-spectrum geometry/coherence constraint, while respecting the user's original EPRL formalization; no new classical geometry branch was built, and no intermediate measurement, alternative spin foam or large numerical calculation is involved.
