[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A real nonzero spatial Fourier mode disappears at the AL limit: exactly how much graph resolution saves it

Keep the true matter-frame color labels if enforcing internal Gauss. On a flat marked T³ take a closed straight periodic orbit C of length L with coordinate l, the real length heat at a>0, A=0, b=0. Its Gaussian driver dW, **reconstructed from actual SU(2) subarc holonomies rather than assumed to equal one edge increment**, has covariance 2a dl in each unit color direction. For fixed unit color u and integer n≠0 the normalizable vector

    Ψ_(n,a)=(2aL)^(-1/2) ∫_C exp(2π i n l/L) u·dW(l)

has norm 1 and actual nonzero translation momentum ±2πn/L along C. This is a kinematic spatial generator, not an eigenvalue of a gravitational Hamiltonian. In the compact-rotor coupled theory its transport coordinates are matter-dressed, hence internal Gauss-invariant. In the purely gauge-reduced theory without that material open-color reference one must not call this particular one-color first-chaos state a singlet.

For every fixed finite graph, the configuration law tends to ordinary AL product Haar as a→∞, and so does the configuration law in the vector Ψ_(n,a). Yet **no normal AL state vector** carries this nonzero spatial momentum. The number of measurements needed to avoid losing the mode can be calculated sharply.

## All estimators from N resolved true links: exact optimum

Split C into N equal true subarcs, measure all group-valued holonomies G_i (including their color matrices, not only their traces), write τ=aL/N and s_n=sinc(πn/N), with sinc z=sin z/z. Then the squared norm of the best L² estimate of Ψ from their joint data, namely its orthogonal projection onto that finite configuration subspace, is **exactly**

    Q_opt = 2τ I_τ s_n²,      I_τ=∫_SU(2) (R_u log k_τ)² k_τ dg.

Here R_u is the unit i u·σ/2 translation derivative and Haar is normalized. Consequently the minimum normalized squared error over *all* estimators is 1−Q_opt. The elementary midpoint spinor estimator S=(2aL)^(-1/2)Σ_i e^(2πin l_mid/L) [2 Im G_i]·u has exact error

    E|Ψ−S|² = 1+(1−e^(−2τ))/(2τ)−2 e^(−3τ/4) s_n.

These are different answers: the conditional score is better than a fitted single character at finite thickness. The factor s_n is the exact loss from unresolved within-cell oscillation. If n is a nonzero multiple of N, the best possible correlation with *any* function of these N links is zero.

Derivation. Add a smooth deterministic color drift ε f(l)u on C, projecting onto an interval I. The independent, central length heat commutes with deterministic left/right color transport, so the perturbed endpoint density on I is the translate of k_τ by exp[εu ∫_I f dl]. The same change in the Brownian driver has infinitesimal score (2a)^(-1)∫_I f u·dW. Conditional on the observed endpoint this gives the exact score −(2a ∫_I f dl) R_u log k_τ(G_I), up to the opposite sign if the opposite right-derivative convention is used. Equivalently the joint characteristic formula below differentiates to the same identity. Sum over independent intervals, normalize and use ∫_I e^(2πin l/L)dl=(L/N)e^(2πin l_mid/L)s_n. For the spinor estimator the variance per color of 2 Im G_i is 1−e^(−2τ); its cross moment with the total driver in that axis is 2τe^(−3τ/4) by true-heat-factorization-and-spatial-momentum.md, and with f it acquires its interval mean. This proves both formulas.

Sharp implications need no assumed statistical independence of neighboring points along C beyond the true heat increments. For all τ>0,

    [2τ e^(−3τ/2)]/[1−e^(−2τ)] ≤ 2τ I_τ ≤ τ/(e^τ−1) < 1.

For the lower bound use the actual spinor: its mean derivative under a unit right translation is e^(−3τ/4), with variance 1−e^(−2τ), so the score Cauchy bound gives I_τ ≥ e^(−3τ/2)/(1−e^(−2τ)). For the upper let J(t)=∫|∇log k_t|² k_t = 3 I_t by isotropy. Differentiate and integrate by parts on the compact group: J'=−2∫(|Hess log k|²+Ric(∇log k,∇log k)) k. The normalization is a round S³ of radius 2 with Ric=g/2. Since ∫ k Δlog k=−J, the squared Hessian term is at least J²/3. Hence J'≤−2J²/3−J. Integrate the differential inequality for 1/J from positive time and then from zero to obtain J≤(3/2)/(e^t−1). At large t one has more sharply I_t∼e^(−3t/2): the leading heat term is 2e^(−3t/4)χ_(1/2), and ∫(R_u χ_(1/2))² dg=1/4. The compact heat character series and its derivatives converge uniformly for t bounded below.

Thus asymptotically error tends to zero **iff** N/(aL)→∞ and |n|/N→0. A fixed N at large a sees at most an exponentially small squared projection, asymptotic to 2τ e^(−3τ/2) s_n² when s_n≠0. Conversely an increasingly fine graph genuinely resolves the momentum; no singular change of spatial frame is necessary. For fixed nonzero n, N∼c aL gives a strictly intermediate resolution-dependent fraction. This is about one concrete normal vector/state signature, not a total Hilbert dimension estimate.

## Even the probability measured in that vector goes to AL on every FIXED graph

For a real f on C, put Y_f=(2a)^(-1/2)∫ f u·dW. On a single interval I with one genuine spin-j representation matrix, its joint Fourier transform factors as a scalar Gaussian characteristic term times

    e^(−a|I| j(j+1)) exp[i z √(2a) dD^j(u) ∫_I f(l)dl].

The scalar factor is exp[−z²∫ f²/2] over the full support tested; the displayed matrix factor is for each observed interval, using the sign for its orientation. This follows by the joint Brownian generator on SU(2)×R: the scalar and compact Casimir commute with the constant-axis cross derivative. Equivalently analytically continue the bounded finite-dimensional drifted matrix formula after the ordinary Gaussian shift identity. On a finite common graph refinement any old edge sharing a segment with C uses this formula on that segment; other edge increments are independent. At each fixed nontrivial spin the possible O(√a) growth of the matrix exponential is dominated by its negative O(a) Casimir. Therefore all joint finite-dimensional distributions of the measured holonomy graph and any fixed finite number of these real Gaussian quadratures converge to the independent product of AL Haar and the original Gaussian variables. One may use linear combinations of real f to include the two sine/cosine quadratures. Uniform Gaussian fourth moments imply that weighting by |Ψ_(n,a)|² does not change the limiting AL finite-graph laws. Thus losing the mode is not solely a statement about its linear overlap with the vacuum.

## Why no normal AL vector with that momentum exists

For **pure-Gauss AL** on T³ use ordinary reduced, nonzero-spin embedded support graphs, removing zero edges and artificial bivalent subdivisions. Distinct geometric supports are orthogonal: there is a private segment carrying nontrivial spin on one of the joint-refinement states; Haar integration kills its overlap. Translating one compact support S by a constant one-parameter flow produces orthogonal fibers whenever S+t v differs from S. Its stabilizer in R is closed (Hausdorff convergence of compact translates); if proper it is discrete. Thus every such noninvariant support has arbitrarily many mutually orthogonal translates at arbitrarily small times. A norm-continuous vector cannot see any of these fibers: if its overlap c with a unit basis vector there were nonzero, its overlaps with every sufficiently small translate would be bounded below by |c|/2, violating finite Bessel. This argument works for general L² vectors, not only finitely supported ones.

The invariant support is a finite union of entire v-flow circles for periodic v: each orbit in an invariant finite embedded one-dimensional graph is tangent to it; finitely many disjoint closed orbits can occur since each is a connected component. A nonperiodic torus direction has orbit closure of dimension ≥2, so no nonempty finite graph is invariant. On each periodic unmarked smooth circle, true Gauss invariance leaves only a function of conjugacy class; these variables are unchanged by a basepoint translation. The full regular subspace is precisely the closed product class-function space of the different periodic flow circles, on which the translation is **identity**. For an irrational nonperiodic flow it is just the AL vacuum. For three independent translation directions the intersection likewise is the vacuum.

This remains true for **raw AL**, hence for the Gauss-projected compact-rotor model whose physical coordinates are the dressed raw U. Decompose raw cylinders into Peter–Weyl components for independent gauge rotations at their vertices. Nonempty charged vertex supports are finite, distinct supports are orthogonal, and their small translates are distinct under a nonzero constant flow. The same finite Bessel argument eliminates every such component in a continuous vector; the remaining subspace is precisely pure Gauss. Periodic full-circle traces are the only extra invariant information, not a way to carry a nonzero continuous momentum. This refines the simpler Euclidean decorrelation argument: a rational torus flow really does retain its entire closed-circuit conjugacy data.

Native LQG.Kinematics.ALSpatialFlowOrbitBound, SHA 647e654096e1607e54f34dec0e8ffc847cc3011cc0aad49fc2171277a25fde3d, verifies residual orthogonal projection and the finite Bessel bound without taking orthogonality as the conclusion. ALResolvedSpatialMomentum, SHA 13492cbe34f19db580314e23fc956c11959e01fee17b7cbdbf94636dad686f5a, checks the exact fundamental impulse and color-coordinate score, real quadrature normalization and finite fit identity. The compact Gaussian conditional score, Ricci/Fisher bound, spatial support classification and infinite-graph limit are proved analytically above; there is no claim of a Mathlib proof of those analytical steps.
