[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Seam-specific area moments of the actual unconditioned outgoing vacuum: new exponent 58/3

This is a NEW physical observable result at the source-free endpoint of soft-cut-area-pressure-and-unmarked-bridge.md. For the real 24-cell ordinary Lorentzian EPRL band with zero equator labels and complete input vacuum, let Psi=T|0>/||T|0>||, with every output slice spin and every true radial/side label unprojected. Let A_C be the sum of the genuine spin-unit areas on the SIX real seam edges of the disk cut, not total cap area. For each finite real gamma (including usual ±137/500),
    c_gamma K^-21 <= Pr_Psi(A_C>K) <= C K^(-58/3) polylog(K).
Thus E[A_C^p] is finite for 0<=p<58/3 and infinite for p>=21. This strengthens the earlier full-area lower moment information (only p<13 known finite for this cut observable) and resolves in particular the existence of its nineteenth moment. The exact seam threshold between 58/3 and 21, including p=20, is NOT solved. All results are for this actual unconditioned outgoing vacuum, not a positive Wilson-selected subnetwork, not arbitrary growing-h normalized states, and not a fitted numerical tail. The new upper comes from a strengthened integrated local K5 bound plus exact global two-replica counting.

## 1. A genuinely stronger low spectator factor in the real noncompact K4 cell

Use the setup of full-unconditioned-strip-area-threshold.md. At h=0 and input vacuum, each output cap and each actual side tetra has at most three active spins and its normalized invariant is unique when admissible. Each actual vertex consists of a K4 of six potentially active edges and the four true zero spokes to the vacuum root. For any three-cycle among the four K4 sites, let its three logarithmic dimensions be c_i, and the remaining three low/spectator logs (joining the fourth K4 site w to those cycle sites) be l_i. The earlier bound for the true integrated local vertex was
    G >= (5/6) sum c_i - sum l_i + (1/2)max l_i
up to a polylog factor in the amplitude. We now prove, for ANY two distinct spectator edges p,q,
    G >= (5/6) sum c_i - sum l_i + (l_p+l_q)/2 .                 (1)
This is uniform at fixed or growing unequal labels and all real gamma, and still for the actual complete integrated vertex. No large-spin stationary saddle, fixed rapidity cutoff, or replacing low principal series by trivial representations.

The genuine three-cycle estimate starts by resolving the three spectator physical transfers in their actual CP1 rank-one form, each with its dimension d_l and unit coherent spinors at its two endpoints. Their scalar factors are the positive spin-independent half Poisson weights p_omega(x)p_omega(y), with integral phi(d(x,y)); phases have modulus one and may be retained until the absolute upper. For each high-cycle site, contract its spectator unit endpoint into its normalized invariant and use the rectangular one-leg bound d_out^(-1/2) for its next high edge. On the noncompact fixed-radius cell cover, use the positive projector site factorization and two HS plus one op connector norms, averaged around the three actual cycle edges. This is exactly the prior true unequal-cycle proof: the spin gain is product d_c^(-5/6), the high-cycle distance envelope has phi powers 2/3, and the unit-cell weight constants are independent of the resolved spectator spinor directions. The four zero vacuum spokes retain phi power one.

At the fourth K4 site w, DO NOT simply take a sup over the three spectator coherent vectors as in the earlier estimates. Select two distinct legs p,q. For fixed coherent vectors in the two unselected legs, contract first the leg q into the actual normalized trivalent invariant. Its one-leg reduced density is exactly I/d_q, so the norm is d_q^(-1/2) for ANY such fixed unit vector. Contract the other unselected leg with its unit vector; the remaining vector v in the selected spin-p factor still satisfies ||v||<=d_q^(-1/2). Now perform the selected physical CP1 angular integral rather than a pointwise bound.

For actual normal y at w, map the angular ray to the centered unit spinor there, eta=unit(g_y^dagger omega), on the ordinary probability sphere. The Jacobian is p_omega(y)^2. The scalar density p_omega(x)p_omega(y)domega becomes f(eta)deta, where f is the positive half-Poisson factor for the relative high-site normal g_y^(-1)x; it has
    integral f d eta = phi(r),    sup f <= exp(r),
r=d(x,y). This is the same physical CP1 transformation used in the original site bounds. Replacing high-site Poisson factors by their comparable fixed cell-center values costs only a universal constant, uniformly in the ray; at w the actual coherent spinors and phase conventions are still retained.

Use Cauchy-Schwarz and the normalized spin-p coherent resolution integral |eta^p><eta^p| d eta=I/d_p. This gives the selected angular factor
    integral f(eta)|<v,eta^p>| d eta
       <= [phi(r) * exp(r)/d_p]^(1/2) ||v||
       <= C (1+r)^(1/2) (d_p d_q)^(-1/2) .
Thus we gain BOTH desired half-dimension factors. The remaining two spectator rays restore their ordinary phi envelopes. We have lost the exponential phi envelope on ONE selected spectator edge p only, replacing it by a harmless polynomial distance.

The genuine H3 five-site cut condition still strictly holds. In units of thirds the three high-cycle edge weights are two; the four vacuum spokes are three, the two unselected spectator edges are three, and the one chosen edge p has weight ZERO. Enumerating the actual 30 nonempty proper cuts gives minimum seven (7/3>2), attained at the high endpoint of that removed spectator edge. All other cuts also strictly exceed the hyperbolic area-growth exponent. The previously detailed finite-point hyperbolic approximate-tree net estimate therefore sums this global cell envelope including the polynomial distance factor, uniformly for all real gamma. Restoring the original dimension prefactors of the three resolved spectator edges yields exactly (1). This is a genuine stronger integrated local inequality, independent of the specific seam observable; it remains valid if some labels are zero or asymptotically much smaller than others.

## 2. The actual seam tail probes only degree-6/degree-6 edges

The six real cut edges are
    (1,11), (1,13), (2,11), (2,14), (4,13), (4,14).
Each is rank-one/rank-three, joining two vertices of degree six. The lower tail of this PARTICULAR observable is the already proved true outgoing Wilson family around any one seam boundary vertex x, since its six active slice edges include exactly two cut edges. On that family Prob(b>K)~K^-21 (squared coefficients proportional to d_b^-22), and A_C=2 sqrt(b(b+1)). Distinct Wilson colors are orthogonal; hence the full seam tail >=c K^-21 with NO removal of other physical configurations.

The global previous upper exponent 13 uses any maximal exterior color, including the true degree-four Wilson families that do not touch our seam. Here fix ONE marked seam edge e and let U be its actual dyadic logarithmic dimension. On the zero equator and input-vacuum geometry a bit-coordinate permutation and complement can carry this edge to (1,7). By its genuine trivalent Gauss condition, at least one of its endpoints has radial log >=U-O(1). Complement, followed by a coordinate permutation if needed, chooses that endpoint to be 1 and the marked edge still (1,7).

There are the following five exhaustive alternatives for its true local high hierarchy:
* no neighbor of 1 has radial log >=U-O(1), in which case ALL six incident slice logs M_(1v)>=U-O(1) (by the ordinary trivalent dimension triangle at each edge);
* a rank-two high neighbor inside rank-three 7 (representative 3);
* a rank-two high neighbor not inside 7 (representative 9);
* the rank-three marked endpoint itself (7);
* another rank-three high neighbor (representative 11).
The stabilizer of the marked 1,7 flag interchanges the two other bits within 7, giving precisely these representatives. This dichotomy uses the actual dimension triangle and bounded dyadic errors, NOT the too weak assertion that logarithms are arbitrary side lengths of a Euclidean triangle. We do not impose U as a global maximum on all the other 35 exterior spins. They and all radial labels may be arbitrarily larger. This distinction is necessary for the full observable tail.

## 3. Complete two-replica power counting and exact witnesses

Squaring the physical outgoing amplitude introduces two independent actual radial configurations R,R' and their genuine full norms with the SAME output labels M. The two-replica symmetric counting of full-unconditioned-strip-area-threshold.md applies unchanged. At one radial hierarchy set Z_e=min(R_x,R_y,M_e). Each actual trivalent spin count with the other two fixed costs at most const exp2 Z_e. Let B be the minimum spanning tree cost on the original actual 14-node link with edge costs Z_e; let J_0 be the minimum spanning tree cost on the augmented graph with one new root, root spokes of costs R_x, and real ordinary link edges of costs M_e. Also rt=min R. The established rooted counting in either replica order, geometrically averaged, bounds all shell spin weights AND actual counts by
    (K(R,M)+K(R',M))/2,
    K=2 sum R +sum M+sum Z+J_0+rt+B.
No assumption that the two radial replicas use the same dominant hierarchy. All prior true normalized slice weights and cap/side counts are included; in this vacuum geometry the tags are unique. The trees are enumeration bounds, not a restriction to tree-like spin configurations.

For each triangle use the existing opposite-matching inequalities G>=1/2(sum six logs + opposite-pair logs), the earlier single-spectator half-gain inequalities, AND (1). In the linear system the latter rows are
    5*sum(c) -6*sum(l)+3*(l_p+l_q)-6G <= 0
for all choices of a K4 three-cycle and of p,q outside it. Add the actual triangle log inequalities, all nonnegative variables, Z_e upper bounds, spanning-tree upper constraints, and the marked-edge equality M_(1,7)=U. For each of the five high alternatives above add its actual log inequalities. The one new exact target is
    2 sum_(24 cells t) G_t - K >= (58/3) U - O(1).               (2)
The same target is established independently in each replica, using its own high case.

The companion contains FIVE rational sparse Farkas witnesses in 115 nonnegative exponent variables. The spanning tree bounds are explicit ACTUAL trees: each tree is independently validated for graph incidence, acyclicity and connectivity, including the augmented root. In each representative, 3 times the target is covered componentwise by a nonnegative rational combination of the reconstructed inequality rows, with 544 nonzero multipliers in total. The five dual certificates and the 115 individual columns of each were replayed on exact integer arithmetic independently of the search. No optimizer is run in the delivered replay. The finite weighted cut proof in the previous section is also independently exhausted. The Lean leaf has five short sparse-column checks in the same format as the earlier full-area result; the mathematical graph-row reconstruction and witness values are in the independent Python companion. No raw floating LP result is used to infer (2).

The bounded additive discrepancies of the actual dyadic spin inequalities only contribute a fixed constant to (2), since the finite certificate multipliers are fixed. The observed seam inequality need not be exactly sharp; we used a conservative rational target 58/3 rather than any numerical LP optimum.

## 4. Complete unmeasured tail summation and source regularity

For wildly larger longitudinal or other exterior colors keep the independent crude all-label coercivity from the previous full-area proof. The opposite-matching average G>= (2/3) sum of the six logs, with the unconstrained independent cost K<=4 sum R+2 sum M, and the actual min vertex degree four, gives a strictly positive lower on gain proportional to the SUM of ALL logs. In the square of the physical amplitude there are two radial hierarchies; geometric averaging yields such a control on their combined total and the common m. Thus in addition to (2) the complete two-replica gain dominates c times the total dyadic label sum. This ensures that the marked-edge tail cannot conceal an arbitrary larger configuration elsewhere. Split the boxes by whether their combined log sum is O(U); there are only polynomially many of those, and otherwise the crude coercivity supplies the target U gain with an extra summable geometric decay. All fixed log factors in local amplitude estimates are absorbed into the stated upper tail polylog.

Since the six cut edges form a fixed finite set, A_C>K implies at least one of their physical spin dimensions is greater than c K. Apply the marked-edge bound to each by physical link symmetry. The actual outgoing norm denominator is nonzero (its positive genuine all-zero contribution) as in the prior full area result. Consequently the COMPLETE outgoing state has seam upper tail <=C K^-58/3 polylog, with the genuine lower event K^-21 as above, giving the asserted moment bounds.

In terms of the actual soft-source vacuum two-band response F(tau)=<T0|0>,exp(-tau A_C)T0|0>>, this proves the true right derivatives through integer order 19 exist and are finite at tau=0, whereas order 21 diverges (with the previously derived at-least-log lower as tau decreases to zero). Order 20 remains unresolved. This is new information about the real source-free spin-foam observable, not an expansion based on a positive selected spin family. No claim is made about an exact moment threshold 21, a full continuum anomaly, or applying the vacuum upper to arbitrary h, cap excitations or high-depth propagated states.

Reproducibility: seam-area-moment-certificates.json stores the five actual tree-based rational witnesses; seam-area-moment-replay.py reconstructs their graph rows, verifies every component in exact integers, and also enumerates the improved physical weighted cuts. SeamAreaMomentThreshold.lean verifies the sparse 115-column comparisons and finite K5 cuts; the actual angular Cauchy/local noncompact estimate and all-scale physical tail are analytically established above.
