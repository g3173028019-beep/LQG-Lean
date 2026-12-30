[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine outgoing macro-color covariance dispersion from one regular source

The actual original source-macro-color-pressure.md estimate applies to a normalized single regular LS product cap X at fixed source color m, in the genuine matched growing reflected h with true rho_h>=c J^-48. Write S=T_h/rho_h, still the full unmeasured self-adjoint contraction including every radial, shape, and noncompact history. For every outgoing fixed macro color list n with dimensions comparable to J, the entire output tag block norm obeys ||P_n SX||<=C J^-13 polylog J.

Fix a macro color annulus with all 36 genuine dimensions in [aJ,bJ], 0<a<b<infinity fixed, and let

    w = sum_(n in annulus) ||P_n SX||² <= 1.

This w is the actual total unconditioned macro-annulus output weight. It is NOT proved bounded below. If w>0, the genuine color readout distribution within the annulus is p_n=||P_n SX||²/w, all output invariant tags retained. We derive a necessary dispersion constraint if this particular macro output does not vanish. No projection or color readout is inserted into any repeated power of S; these are statistics of the actual outgoing vector.

Each p_n<=C J^-26 polylog(J)/w, thus its finite discrete Shannon entropy satisfies

    H(p) = -sum_n p_n log p_n >= 26 log J + log w - O(log log J).

This follows immediately by averaging the pointwise negative logarithm lower bound. In particular if w>=c J^-delta, delta>=0 fixed, then H(p)>=(26-delta) ln J-O(ln ln J). If w stays of order one, delta=0.

Regard the actual list of 36 integer color dimensions (2j+1) as a random vector N on this probability distribution, and let Sigma be its real covariance matrix, in the ordinary independent color coordinates. This counts every physical color once; the half-dimensional shape multiplicities are already included in p_n. Introduce an independent, mean-zero, unit-side uniform cube U in R^36, solely for the mathematical entropy estimate. The cubes around distinct lattice points have disjoint interiors, so the continuous differential entropy of Z=N+U is exactly H(p): each density value p_n is constant on a unit-volume cube. Cov(Z)=Sigma+I/12, a strictly positive matrix. The Gaussian with that mean/covariance maximizes differential entropy; comparing its log density to the true density by nonnegative KL gives

    H(p)=h(Z) <= (1/2) log((2*pi*e)^36 det(Sigma+I/12)).

This argument never changes the actual outgoing state or color amplitude. It proves the genuine covariance lower bound

    det(Sigma+I/12) >= c0 w² J^52 / polylog J.                 (1)

Since each n_e lies in the fixed macro annulus, every coordinate variance is <=C J² and every eigenvalue of Sigma is bounded by its trace <=C' J². Suppose at most fifteen eigenvalues of Sigma exceed J^(1+epsilon), with fixed epsilon>=0. At least 21 are then <=J^(1+epsilon); adding I/12 only changes constants in these upper bounds, so

    det(Sigma+I/12) <= C J^(21*(1+epsilon)+2*15)
                    = C J^(51+21epsilon).                  (2)

If w>=c J^-delta with 0<=delta<1/2 and 21epsilon+2delta<1, (1) and (2) contradict as J grows, with all fixed logarithmic powers negligible. Consequently, for every such choice,

    at least sixteen covariance eigenvalues of Sigma
    exceed J^(1+epsilon) for all sufficiently large J.       (3)

For order-one macro output w>=c one may take any fixed epsilon<1/21. Its true outgoing macro color law then has sixteen orthogonal color directions with variance asymptotically beyond the regular sqrt(J) coherent width by a polynomial factor. Since (1) also bounds the product of diagonal variances by the Hadamard determinant inequality, that same conclusion applies to at least sixteen of the original coordinate variances. The directions in (3) may depend on J, and their fluctuations need not grow to the full order-J width. No Gaussian covariance assumption was made about the actual color law; the Gaussian is only the rigorous entropy maximizer.

This extends the earlier finite-output-window suppression to an unconditional quantitative necessity on any nonvanishing outgoing macroscopic color response from ONE fixed regular incident color/tag ray, without imposing any condition on output shape, Regge stationarity, or the unknown whole pressure exponent. If w itself tends to zero faster than the stated bound, the result makes no assertion about the normalized postselected law. It likewise makes no claim about arbitrary input superpositions across many distinct colors or eventual coherent return at a later depth. This is a physical statistics consequence of the original entire unmeasured map, not a proposed measured dynamics or a new spin foam.

MacroColorCovariance.lean checks the cleared exponent gap, threshold count and actual pressure-bound exponents. The original all-tag macro source estimate, positivity of output color weights, entropy comparison and covariance inequalities are analytic as above.
