[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Neutral Gowdy orbit-area reconstruction all the way through the mean-preserving phase

**Upgrade to gowdy-killing-length-chaos-and-neutral-orbit-area.md.** Keep its full polarized vacuum Gowdy reduction, marked torus cycles, normalized Fourier-shell field X=P/2, covariance K(r)=b log(1/|2sin(r/2)|)+R(r), and annular prescription. The previous open point was 1≤b<2: each length has finite expectation but the vacuum has no finite squared norm after application of its length operator. In fact for *every* 0<b<2,

    Aδ(f) → A₀ ∫ f dμ in L¹ of the configuration vacuum,
    Aδ(1) → A₀ I in strong resolvent sense on the physical subspace.

For 0<b<1 the stronger L² conclusion remains. For 1≤b<2, even at fixed small δ the nonnegative Aδ(1) has **infinite** second moment, so replacing L¹ here by L² is impossible. The geometry survives in a weaker, precisely specified operational sense. This is about the fixed-time metric of the specified exactly reduced model, not a full LQG spectral-area claim.

Let W_N(x,y)=X_N(x)−X_N(y) and write its mean-one exponential as :exp W_N:. Its integration combines the two separate length martingales with the compensating factor exp K_N(x−y). Disjoint Fourier shells are independent, so the integral with any fixed positive geometry weight is a nonnegative martingale. The nontrivial issue is **uniform control as y−x approaches zero while the same-sign lengths individually have infinite variance**.

### 1. Uniform integrability of normalized local dipole mass, without a moment assumption

Partition the angle circle into equal cells I_i of size ℓ comparable to δ (choose the integer cell count so δ/2≤ℓ≤δ for all small δ). In the dimensionless Aδ(1)/A₀ let Y_i,N be the contribution with x in I_i divided by μ(I_i); its expectation is one. The normalized weight on (x,y) is dμ(x)dμ(y) ρδ(y−x)/μ(I_i). After rescaling x=x_i+δu, y=x_i+δv it is bounded by a fixed constant times du dv on a fixed rectangle, with 1≤v−u≤2. Periodic charts including the seam are taken by lifting this one small union to the line.

For two dipoles inside that same cell the neutral-field covariance, uniformly in N and δ, has the *pointwise upper bound*

    const + b log⁺ min(M,1/|u-u'|) + b log⁺ min(M,1/|v-v'|),
    M=max(1,ceil(Nδ)).

Indeed the two like-charge logarithms come from K_N evaluated at δ(u−u') and δ(v−v'). Each of the two opposite-charge separations is at most a constant times δ, and its covariance is therefore at least b log min(N,1/δ)−O(1). Subtract this quantity from each of the two like-charge terms, using the uniform partial harmonic-sum estimate from the preceding note. Absolutely summable spectral corrections contribute only O(1). No lower correlation bound or independence of the real two lengths is needed.

Compare to a *reference* field on the rescaled rectangle given by X¹_M(u)+X²_M(v)+G, where the two known subcritical circle log fields of coefficient b and cutoff M are independent and G is an additional independent constant Gaussian. Take the reference circle comfortably longer than the rectangle; its Fourier partial log kernel agrees with the above positive-log form up to a uniform bounded error. Choose Var G to dominate that error. The reference normalized exponential integral is bounded by a fixed constant times the product of the two independent reference total masses and the normalized lognormal from G. Both masses are mean-preserving subcritical martingales for b<2 [Berestycki](https://arxiv.org/abs/1506.09113), [Shamov](https://arxiv.org/abs/1407.4418). Their product (and the independent common factor) is itself the conditional expectation of a single integrable R∞ with respect to the reference shells and G.

Apply Gaussian convex comparison to F_T(s)=(s−T)⁺, pointwise increasing and convex. For completeness its finite quadrature proof interpolates the two covariance matrices while subtracting each variable's half-variance in its exponential: the derivative is one half the sum of covariance-difference entries times the nonnegative expectation of F'' times two positive exponential weights (the F' terms cancel with the normalization). Smooth convex approximants give the kinked function; finite cutoffs have continuous sample paths, so the same bound follows by quadrature. Jensen for the reference conditional expectations gives

    sup_(δ,i,N) E[(Y_i,N−T)⁺] ≤ E[(R∞−T)⁺] → 0.

Thus at each fixed δ all these positive martingales are closed by their limits. On the annulus, K_N→K uniformly; the two individual subcritical measures converge weakly almost surely and place no mass on each deterministic cell boundary (their expected measure is dμ). The limit Y_i is therefore exactly the requested integral of the **already constructed M⁺,M⁻** and exp K, not an alternative dipole object. It has E Y_i=1 and the same uniform tail bound.

### 2. Capped local pieces decorrelate; the infinitely variable raw pieces need not

Write φ_T(s)=min(s,T). For two cells whose separation is at least a fixed η>0, with δ≪η, the absolute cross covariance of any one first-cell dipole field and any second-cell dipole field tends uniformly to zero, first N→∞ then δ→0. It is a mixed second difference of K. The log portion is O_η(δ²) by the genuine chord cancellation or smoothness there; the continuous R contributes at most twice its modulus of continuity at 2δ. At finite N the convergence to K is uniform on closed separated angular sets, so this statement applies after removing N for each fixed δ.

For a finite positive quadrature of Y_i,N, the total derivative of φ_T(Y_i,N) with respect to its *dipole field values* is φ'_T(Y_i,N)Y_i,N≤T, even when the individual length's second moment diverges. The same bound holds with 2T for smooth approximants of the cap. Interpolate the joint Gaussian dipole fields of two cells from independent to their true coupling, keeping each within-cell covariance fixed. Integration by parts differentiates only the cross block: the derivative of the expectation of the two capped masses is the sum of cross covariance entries contracted with their two nonnegative cap gradients. Consequently its absolute value is ≤4T² times the supremum of the cross covariance, uniformly in quadrature. Removing quadrature and N is justified for bounded caps by continuity at finite N and the just-proved almost sure limits. This yields vanishing far-cell covariance for each fixed cap in the stated limit order.

Consider Sδ,T=Σ_i μ(I_i) φ_T(Y_i). Pairs with cell separation under η have total weight O(η+δ), and their capped covariance has absolute value ≤T². The other pairs have the preceding uniformly vanishing bound as δ→0. Hence Var Sδ,T→0 by first sending δ to zero, then η to zero, at fixed T. Uniform integrability bounds both E|Aδ(1)/A₀−Sδ,T| and |1−E Sδ,T| by E[(R∞−T)⁺]. Sending T to infinity proves L¹ convergence. With continuous bounded f, replace it by its value on each cell; the L¹ error is at most its modulus of continuity times the known mean total mass. The strong-resolvent conclusion follows as in the preceding note. Neither an unjustified second moment nor independence of adjacent dipoles is used.

### 3. Sharp distinction from square-integrable operator convergence

At fixed δ take h,k in two smaller, positively weighted and disjoint subintervals of the annulus. As r=x−x'→0, the like-charge term at r has weight of order |r|^(−b); r+h−k and the two opposite-charge separations stay away from zero. This gives divergent raw second moment for b≥1. More precisely, the finite-martingale fourth-moment integrands converge pointwise there; Fatou says the cutoff second moments are unbounded. Since the positive martingale was proved closed in step 1, its being a conditional expectation of the limit shows by Jensen that the limiting variable also cannot be in L². This explains why the capped comparison is essential and why the limiting positive area can be measured in probability without controlling the squared norm of unbounded finite-resolution area operators on the vacuum. No claim is made for critical or supercritical alternative length normalizations.

**Native boundary.** ALGowdyHeavyTailFusion verifies the grid-weight inequality for an arbitrary finite cross covariance contracted with two positive capped gradients, the exact total cap influence and the uniform D T² bound, in an ordered field. The Gaussian interpolation identity is derived above; the subcritical input is established external GMC theory. The covariance comparison and continuum truncation argument are analytic, not a Lean formalization of stochastic integration or of the whole reduced Einstein theory.
