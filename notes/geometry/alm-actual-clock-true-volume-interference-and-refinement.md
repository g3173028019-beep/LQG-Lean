[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual finite original-time interference of genuine positive AL volume, and its coarse/fine phase comparison

The earlier local volume response at a dust star was inferred near preparation from a nonzero initial derivative. Here a different spectral argument proves genuine recurring volume-band interference at any designated finite ORIGINAL clock horizon, and permits its comparison across an ordinary geometric subdivision. It does not require control of higher time jets or long-scaled-clock graph dynamics. Every participating state remains in the actual strictly nonzero AL volume sector at all times.

## 1. Original source noncommutation on geometry that can really be subdivided

Take the true surrounding tetrahedral star chart with nonzero orientation factor and the original signed ALM dust source, with the chosen allowed spin-two loops. Use an actual rectangular Kuhn tetrahedron with vertices 0,(a,0,0),(a,b,0),(a,b,c), a,b,c>0, as in the repeated dyadic physical-cell geometry. Its outward doubled face-area vectors, putting p=bc, q=ac, r=ab, are

    f0=(p,0,0), f1=(-p,q,0), f2=(0,-q,r), f3=(0,0,-r).

They close, have f0 dot(f1 cross f2)=p q r>0, and satisfy

    (f0 cross f3) dot(f1 cross f2)=p² r²>0.                  (1)

Thus a genuinely nonzero complementary-wedge contraction exists on the actual geometric cells used for refinement, not solely on an unrelated equal-area isosceles illustration. The sufficiently large old spins are rounded in the true face-area ratios; the regular coherent Gauss packets use these nondegenerate shapes with strict closure in the limiting data. The source loop is a real new special loop at the actual (0,3) wedge. Relabeling the original 0,1 wedge of qsd-special-loop-coherent-dust-volume-slope.md changes only the fixed orientation signs of that earlier off-diagonal argument. Its general source matrix-element expression for the no-loop coherent and normalized one-loop character test is

    k^(-1) <psi1,[V,H_D] psi0>
        -> const (d0-d3) dot(f0 cross f3)/v0,

with d_i the true classical derivative of the surrounding oriented AL cubic followed by the volume square root and v0>0. Under closure the derivative difference contracted with the wedge is a fixed nonzero multiple of (f1 cross f2) dot(f0 cross f3), as obtained by the same signed-triple differentiation with the labels exchanged. The exact source inverse roots, angular character contraction of h^a and opposite endpoint generators, and finite-degree regular coherent estimates are those of that earlier source derivation. Equal old spin labels were used there for the symmetry simplifying *diagonal* velocities in the isosceles example, not for the nonzero off-diagonal coefficient. The genuine four-ray large-spin gap in the fixed ancillary chart also remains available for arbitrary unequal spin ratios.

Equation (1) proves this matrix element is nonzero at each sufficiently large finite old spin scale, separately on the coarse and the congruent half-edge daughter geometry. On its two finite input/test graphs and the corresponding finite first generator images, choose a bounded true volume spectral cutoff agreeing with V. The same matrix element then witnesses noncommutation of that bounded volume effect with an actual local source self-adjoint extension. In particular some actual bounded spectral projection P=1_{V in J} of AL volume does not commute with the genuine unitary, since if every volume projection did, every bounded function of volume would. This use of the known genuine source commutator is solely to establish the existence of a noncommuting bounded volume effect; no higher-jet claim is used below.

The exact V-zero sector from alm-dust-four-ray-invariant-positive-volume-gap.md is fixed by the original dust unitary and commutes with all such volume effects. Therefore the noncommutation occurs on the true V-positive complement, where the actual volume has a fixed positive spectral gap for all graph histories. All subsequent states and spectral operations restrict to that reducing complement. All exact original QSD/Master point membership and physical norms remain those of the established selected sector.

## 2. Arbitrarily sharp frequency localization while retaining a nonzero volume matrix element

Write A=H_D/hbar for the genuine unscaled actual source frequency and E its spectral measure on the positive-volume sector. Since P does not commute with exp(-itA), it fails to commute with some half-line projection E((−infty,a]); otherwise the spectral theorem would make all its source unitaries commute with P. The corresponding cross block E((−infty,a]) P E((a,infty)) is nonzero. By strong convergence of the truncated projections there are finite closed frequency intervals I,J with sup I<inf J such that

    M0=E(I) P E(J) != 0.

Here we may shrink away a positive gap on the upper side and increase the finite endpoints until a nonzero block is retained. This uses only actual source spectral measures, not a claimed discrete spectrum or continuous density.

There exist definite support points lambda_- in I and lambda_+ in J such that for arbitrary narrow intervals around these points the true cross block is still nonzero. To see this divide each finite interval into finitely many closed subintervals of half the previous length (choose disjoint measurable pieces at shared endpoints, then use their closures). At least one pair of sub-blocks of any nonzero block is nonzero, otherwise their finite sum would vanish. Iterate, retaining the nonzero block in nested closures of both intervals. Their diameters go to zero, so each has a unique limiting point. Every neighborhood of the pair contains some nonzero block of this sequence. The gap Delta=lambda_+-lambda_->0 is bounded below by the original separation. Neither point is assumed to be an eigenvalue.

For any eta>0 therefore choose actual spectral bands L,R of radius at most eta about these fixed points with

    M=E(L) P E(R) != 0.

Let m=||M||>0. Pick unit vectors u in ran E(L), w in ran E(R), with phase chosen so that A0=<u,Pw> is real positive and A0>=3m/4. Such approximate norm attainment follows from the definition of operator norm: choose w with ||Mw||>=3m/4 and take u=Mw/||Mw||. Both vectors are exact normalizable positive-volume physical states, and the selected disjoint source bands are invariant under the true clock. Their original core metric area labels are fixed. Selection probabilities, m and absolute contrast can be arbitrarily small when eta shrinks; no uniform bound on them is inferred.

## 3. True finite-time volume interference with relative-error control

Let U(t)=exp(-itA), t the actual dust proper time. The off-diagonal volume block at real time t is
    E(L) U(t)^* P U(t) E(R)=U_L(t)^* M U_R(t).
The spectral theorem on these two bands gives
    ||U_L(t)-exp(-it lambda_-)I|| <= eta |t|,
    ||U_R(t)-exp(-it lambda_+)I|| <= eta |t|.
Crucially, estimating the off-diagonal operator itself rather than the entire evolved state yields

    ||U_L(t)^* M U_R(t)-exp(-it Delta)M|| <= 2 eta |t| m.    (2)

This is a RELATIVE bound in units of the possibly tiny exact m. It does not require the geometric matrix element to stay bounded below as spectral windows shrink.

Prepare the two exactly orthogonal coherent superpositions psi_±=(u±w)/sqrt(2). The actual time-dependent difference of their true AL volume-band measurement probabilities is

    C(t)=<U(t)psi_+,P U(t)psi_+>-<U(t)psi_-,P U(t)psi_->
        =2 Re <u,U_L(t)^* M U_R(t)w>.

Thus |C(t)-2A0 cos(Delta t)|<=4 eta |t| m. For any prescribed finite T, choose eta>0 with 2 eta T<=1/4. At each even phase time t=2n pi/Delta with |t|<=T we have C(t)>=m>0; at each odd phase time t=(2n+1)pi/Delta with |t|<=T we have C(t)<=-m. The fixed support gap Delta is chosen BEFORE the window width. Arbitrarily long finite horizons containing arbitrarily many such genuine sign changes are possible, without comparing different scaled times or imposing a finite truncation on the source. The state preparation may depend on T. Every time in the interval, including the contrast reversal times, actual AL volume is at least the prior rigorous positive gap with probability one in both states.

This is a real dynamical physical volume probability, not a loop-occupation marker or a conserved old-area surrogate. It does not specify the wavelength or amplitude of a classical metric trajectory, or claim an order-one interference amplitude independent of k or T. Signed dust source frequencies need not both be positive; the theorem restricts true volume, not the sign of dust energy. Transfer to the distinct unsandwiched positive scalar-clock generator requires its own noncommutation and domain argument.

## 4. Genuine collective coarse/fine bulk-volume phase intertwinement

Apply the preceding localization separately to a coarse Kuhn cell and its genuine half-edge congruent fine-type cells: both have (1), and each possesses its own actual volume-band projector, support pair and positive exact gap Delta_c, Delta_f. Coarse and fine source frequency units are BOTH H/hbar in the original dust clock, so no sqrt(k) normalization or retiming is allowed. For any epsilon>0 choose positive integers p,q with |p Delta_c-q Delta_f|<epsilon by the elementary fractional-part matching of alm-collective-actual-clock-energy-refinement.md. Use enough repeated real coarse stars and true fine descendants (eight-to-one subdivision) to realize p coarse selected stars and q fine selected stars of the specified cell type. All other stars are included in their actual sector dynamics with the same state in both branches of each respective geometry.

On the parent selected sites put u_c at all p sites in the low branch and w_c at all p sites in the high branch. On the fine selected sites do the analogous q-fold choice. The actual collective volume observables are the products of the local AL volume spectral events:

    P_c^coll = product of the p commuting true P_c at the selected sites,
    P_f^coll = product of the q commuting true P_f at the selected sites.

They are genuine AND events about local interior volumes, not an additive coarse-volume operator or an invented interaction. On each graph the off-diagonal block between these collective spectral rectangles is the tensor product of the actual single-site blocks, with norms m_c^p,m_f^q. The sum-frequency widths around the low and high collective center are p eta_c and q eta_f. These estimates refer to the selected product realization of the full original source; there is no assertion of general graph-changing intervertex interactions.

Choose local u,w approaching the appropriate operator norm more closely so that A0_c>=(1-1/(4p))m_c and A0_f>=(1-1/(4q))m_f. The total off-diagonal matrix elements A_c=A0_c^p and A_f=A0_f^q then exceed 3/4 of their respective block norms, using the elementary Bernoulli inequality. Normalized superpositions of the two orthogonal branches have exact positive norm; both branches and all superpositions stay in every selected site's V-positive complement at all real times. The measured contrast C_c(t),C_f(t) defined by reversing the sign between the branches satisfies

    |C_c(t)/C_c(0)-cos(p Delta_c t)| <= (8/3) p eta_c |t|,
    |C_f(t)/C_f(0)-cos(q Delta_f t)| <= (8/3) q eta_f |t|.

Here the two positive initial contrasts are actual calibration measurements and need not be equal. Since |cos(x)-cos(y)|<=|x-y|, at the SAME finite physical clock,

    |C_c(t)/C_c(0)-C_f(t)/C_f(0)|
         <= |t| [epsilon+(8/3)(p eta_c+q eta_f)].

The support point construction is decisive: after p,q are fixed, one can shrink the actual frequency intervals to any eta while retaining a nonzero volume block. Thus any fixed real-clock horizon can be matched to arbitrary prescribed relative accuracy, without assuming exact finite-color spectral overlap. This is a coherent genuine energy-refinement comparison which also transports a nontrivial measured interior-geometry contrast in appropriately correlated multi-cell events. The ordinary old-face geometric area relation is the same as the true subdivision; full additive-volume intertwinement, uniform local contrast absolute size and a genuine continuum local propagator remain unproved. The collective events may involve many distant cells and the absolute calibration contrasts can be very small. This is not a proof of coarse/fine equality of every geometry observable or absolute dust energy background.

**Verification.** ALMFiniteClockVolumeCoherence.lean checks the real Kuhn flux closure, cubic and nonzero complementary wedge contraction, relative-error sign guarantees, normalization, product-deficit inequality and common-clock frequency mismatch. The actual source noncommutation input is identified to the previously checked off-diagonal ordered matrix element, and the finite true spectral localization, operator-norm estimates, positive physical sector and refinement argument are analytic.
