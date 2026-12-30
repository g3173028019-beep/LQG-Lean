[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two distinct central focusing laws in the original Einstein–dust developments, recovered from pre-caustic HLL graph responses

On the very same previously studied periodic H_*(1+cos(H_* x)/4) slice the Brown material clock reaches a *weak* central shell crossing while the Gaussian clock still has positive longitudinal length and finite curvature there. Gaussian focusing comes later; on approaching it the radial tide has a logarithmically enhanced strength relative to all weak shell crossings: R_G is asymptotic to 2/[3σ²|log(bσ)|], σ the remaining central proper time. Every ball of Jacobi fields around that observer loses its three-volume. The Brown scalar also diverges, but at its central crossing a generic freely falling ball retains finite nonzero volume. Neither clock is changed, and this predicts **two continuum caustics**, not termination of either finite-graph self-adjoint quantum unitary.

## Exact scalar normal form up to central focusing

Keep the sign and conventions of canonical-dust-plane-central-flow.md. The center has H(0)=b>0, H'(0)=0, H''(0)=−c b³, c>0. Choose a smooth analytic plane-symmetric profile with initially |j|<E, as the cosine example does. Let D=(1+3bτ/2)^(2/3) be its transverse proper ruler, A=D y the central longitudinal ruler, and R the spacetime Ricci scalar. Brown has

    y_B=1−(4c/15)(D−D^(−3/2)),       R_B=3b²/(D³ y_B).

This has one finite simple zero D_B>1 for every c>0. For the Gaussian clock the earlier exact system gives D y''+(5/2)y'=Z and Z'=−c D^(−5/2)y^(−2). Elimination of Z yields the scalar third-order equation in *actual* central Einstein proper-radius variables:

    (D^(7/2)y'')'=−c y^(−2),       y(1)=1,    y'(1)=y''(1)=0.          (1)

No radial derivatives are discarded in making this reduction: Z is the previously derived normal derivative of B_r/A at the reflection plane. The central normal energy is
    R_G=3b² M/(D³ y),    M=1+(2c/3)∫₁ᴰ z^(−3/2)y(z)^(−2)dz.
Equation (1) makes y strictly decreasing and concave once D>1. Any already negative derivative forces a finite endpoint by its tangent-line bound. If y stayed bounded away from zero at that endpoint, the smooth finite integral system would extend it. Hence y↓0 at a finite D_G>1. On each compact strictly earlier interval A and B=D stay positive, so the original analytic Einstein PDE germ in canonical-dust-finite-epoch-ricci.md gives an actual neighborhood of this part of the marked observer. Separate branches need not extend past distant off-center shell crossings; the statement here concerns this marked worldline and its locally constructed tube.

## The logarithm is forced; no assumed power-law ansatz

Put C=c D_G^(−7/2), x=D_G−D. Use the monotone y as the independent variable and v(y)=−dy/dD>0. At sufficiently small y the inverse D(y) is smooth. Write a(y)=−y''=−v dv/dy. By (1),

    a(y)=c D(y)^(−7/2) [ I₀+∫_y^y₀ du/(u² v(u)) ].

Here y₀ is any fixed interior ruler with nonzero v; I₀ is finite. As y decreases v increases. Thus a(y)≤K/y and v(y)²≤K'(1+log(1/y)) by integrating −v dv/dy=a. If v stayed bounded, the same integral expression would instead give a(y)≥k/y and would force v→∞, a contradiction. In particular yv(y)→0 and |y v'/v|≤K/v²→0. The integral ∫_y^y₀ du/(u²v(u)) and 1/(y v(y)) both diverge. Comparing their derivatives gives ratio tending to one, since the latter derivative has the extra factor 1+y v'/v→1. It follows that

    a(y)∼C/[y v(y)],             v(y)³∼3C log(1/y).

The second relation follows by integrating −(v³)'=3v a∼3C/y. Also x=∫₀ʸ du/v(u)∼y/v(y), by the same derivative test and y v'/v→0. Consequently, with L=log(1/x),

    y(D)∼(3C)^(1/3) x L^(1/3),         −y'(D)∼(3C L)^(1/3).

In contrast the Brown ruler approaches zero linearly. The Gaussian flux integral has an integrable bounded prefactor z^(−3/2) tending to D_G^(−3/2); since the underlying integral diverges, M∼(2c/3)D_G^(−3/2)/(y v). Substitution gives R_G∼[2b²/(3D_G)]/[x² log(1/x)]. Since x∼bσ/√D_G for σ=τ_G−τ, the physical result has the universal leading coefficient

    R_G(τ) ∼ 2/[3 σ² log(1/(bσ))] .

The constant unit scale inside the logarithm can be replaced by any fixed positive time inverse. Brown instead has R_B=Θ((τ_B−τ)^(−1)), with an amplitude depending on its initial gradient. Both singularities have nonzero positive divergent *orthonormal* radial tide, not merely a zero coordinate-cell volume.

## Distinguish a matter-label caustic from collapse of every freely falling Jacobi ball

In the parallel orthonormal frame along the center the two transverse tidal eigenvalues are finite, b²/(2D³). The radial diagonal one is R/2−b²/D³. The metric symmetries here make these exact, and A(τ) solves the radial Jacobi equation. The two independent radial solutions are A and A∫^τ dτ'/A² on a regular interval. For Gaussian A∼const·σ L^(1/3), so the second solution is asymptotic to a constant times L^(−1/3), also tending to zero. To verify that asymptotic differentiate σ^(−1)L^(−2/3); its derivative has the leading magnitude σ^(−2)L^(−2/3). Transverse Jacobi solutions stay bounded up to the finite endpoint, since their coefficients do. Therefore every three-dimensional initially regular orthogonal Jacobi volume tends to zero on this timelike worldline. In particular it is Tipler-strong there. The double integral of the radial tide diverges logarithmically in L, in agreement with this direct deviation-field test.

For Brown A∼const·σ_B, and the second radial solution has a nonzero finite limit. Starting at any interior τ₀, the point-emitted radial Jacobi field A∫_(τ₀)^τ dτ'/A² has that limit, while the two transverse fields D∫_(τ₀)^τ dτ'/D² have finite positive limits. Their determinant does not vanish. This is a timelike Tipler-weak shell crossing on this central line, despite divergent scalar curvature and the vanishing of the *particular comoving* radial separation A. It is not a general normal-extension statement for the Brown solution, nor an assertion about the strength of every other geodesic.

## Directed integer enclosure for the original finite-amplitude cosine slice

For H(x)=H_*[1+cos(H_*x)/4] one has b=5H_*/4 and c=16/125. Write X=√D. Brown crosses where 15·125 X³−4·16(X⁵−1)=0, uniquely for X>1. Its sign changes strictly between 27/5 and 65/12. In contrast the Gaussian clock still has a strictly positive longitudinal ruler at X=11/2. The continued Gaussian endpoint is enclosed by

    (27/5)² < D_B < (65/12)² < 121/4 < D_G < 33 .

Here are full validation details for the nontrivial Gaussian inequality. For (u,v,I)=(1−y,−dy/dD,∫₁ᴰ y⁻²), Eq. (1) becomes

    du/dX=2Xv,        dv/dX=2cX⁻⁶ I,       dI/dX=2X/(1−u)².

All three coordinates increase from zero before the first zero of y. Subdivide X from 1 to 11/2 in 900 steps of length 1/200; store upper and lower triples in units S⁻¹=10⁻¹⁰. On each step use the tentative closed tube u≤u_hi+1/400<1. Bound first I by its upper left value plus 2 X_right times the step divided by the squared residual of that tentative tube; next bound v with the upper I just obtained and X_left⁻⁶; finally bound u with that upper v and X_right. All upper increments are rounded **up** to S⁻¹. Require that the new upper u is still in the tentative tube. This is a first-exit inclusion: in the interior the three integral upper bounds hold, and the increase is strictly below its endpoint bound at every earlier step time (the endpoint guard itself may be nonstrict). Thus no earlier exit can invalidate the bounds. Lower increments, rounded **down**, use previous lower v,I,u, with X_left for u,I and X_right⁻⁶ for v. The entire rational recurrence is encoded in the Lean leaf, with guarded segments chained by the same exact endpoints; a failed guard yields none, never a substituted bound.

At X=11/2 the certified interval is
    0.9064650828 ≤ u ≤ 0.9574204202,
    0.0354871665 ≤ v ≤ 0.0377730786.
Consequently y>0.0425 there. Concavity now bounds the remaining D-time by y/v ≤(1−0.9064650828)/0.0354871665, giving D_G<33. This result uses no extrapolation of an ordinary floating-point integrator into a singularity. Each D bound converts monotonically to central proper time by τ=2(D^(3/2)−1)/(3b).

## Which parts of the focusing histories are actually recoverable from the original graph?

At each fixed pre-caustic D, intrinsic finite-amplitude Gaussian observables are obtainable from the entire sequence of physical graph preparation responses; a small complex contraction disk estimated from above is not an artificial barrier here. The exact Volterra equation is u=c L_D[(1−u)⁻²] with the positive kernel of canonical-dust-late-tidal-scattering.md. Start iteration at zero. If c is strictly below the first central-caustic gradient at that D, comparison with the actual solution bounds all iterates by its maximum u(D,c)<1 throughout [1,D]. They increase monotonically to the unique Volterra solution; this follows by bounded convergence, uniqueness in the positive regular domain, and continuity of the integral kernel. Expanding (1−u)⁻²=Σ_(k≥0)(k+1)u^k at every iteration gives nonnegative coefficients; at c they sum to the actual iterate by induction and nonnegative-series composition. Each coefficient of order m stabilizes after at most m iterations because the outer map contributes one extra c. Interchanging the nonnegative limits gives the full solution at c, not only a formal series. The same reasoning for the positive numerator M and factor (1−u)⁻¹ gives the *actual* normalized scalar r_G=M/y. Brown r_B=(1−c B₁(D))⁻¹ has its explicit convergent series on its own pre-caustic interval.

More precisely define c_*(D) as the supremum of positive gradients c for which the Gaussian central solution remains regular through the chosen D>1; this is an interval by the same comparison. For small c regularity follows from the Volterra contraction; c_*(D)<∞ because u≥c L_D[1] and L_D[1](D)>0. As c↑c_*, y(D,c)↓0: a common strictly positive lower bound would apply throughout [1,D] by monotonicity in D and would bound the entire first-order system there; continuous dependence would extend it beyond c_*. Thus r_G(D,c)→∞ as c↑c_*. The positive Taylor coefficients, convergent for every 0≤c<c_* and unbounded in sum at the threshold, determine the actual focusing curve by

    1/c_*(D)=limsup_(p→∞) ( [c^p] r_G(D,c) )^(1/p).

Every fixed-p coefficient on the right is a genuine limit of the original localized HLL h_c / AL-volume experiment: at fixed epoch and finite graph take the effective semiclassical limit on a regular homogeneous neighborhood, extract the p-th preparation variation, then refine the graph. Only then increase p. Translation equivariance at order p involves modes through pk only; one need not run an unfiltered nonlinear fixed-amplitude Brown mesh through its caustic. Approaching the singular epoch is last. This gives a graph-response characterization of the classical focusing threshold, and distinguishes this positive result from claiming a quantum curvature blowup at any finite graph or any specified spectral regulator. No continuum extension through either singularity has been inferred.

**Proof status.** The true three-equation Einstein reduction, inverse asymptotic proof, Jacobi volume classification and all-order response argument are analytic. Stock Lean 4.37.1 checks the differential cancellation, proper-time coefficient, Brown root signs, every guarded integer enclosure on [1,11/2] and the final concavity window. No paper correction is being asserted.
