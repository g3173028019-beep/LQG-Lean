[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The square root in the true self-dual area changes the many-colour entropy before ordinary log prefactors

Use the original [Ben Achour–Noui–Perez, arXiv:1607.02380v1, PDF Eqs. (2.2),(2.5)](https://arxiv.org/pdf/1607.02380v1#page=4) analytic-continuation residue, J=0. As in [the all-colour note](horizon-selfdual-many-colours.md), the explicit statistical choice is one independent ds_i per puncture, z^n/n! with fixed fugacity z>0, and true dimensionless area `Q'=Σ√(1+s_i²)`. Use n≡3 (mod 4) so that the *signed original static* residue is positive, or equivalently all odd n with static absolute magnitudes; no assertion for an arbitrary signed ensemble. Fix a physical shell Q≤Q'≤Q+δ of fixed width δ>0. Put u₀=(z/2)^(1/3). Then
```
 log M(Q,0;δ)= πQ + 3u₀ Q^(2/3) − (π/6)u₀² Q^(1/3) log Q
           + u₀² [2c(π)+(π/6)log(z/2)] Q^(1/3) + O_(z,δ)((log Q)²),
 c(b)=1/(4b)−(b+1)exp(−b)/(2b)+(b/4)log(b/2)
      +(b/2)[EulerGamma−1/2+E₁(b)],  E₁(b)=∫_b^∞ exp(−v)dv/v.
```
The approximation √(1+s²)→s preserves the leading BH coefficient π and the 3u₀ Q^(2/3) correction in this convention. It **removes the Q^(1/3)log Q term**. Thus a one-puncture difference locally of order 1/s cannot be dropped in a precision thermodynamic prediction. This distinction belongs to this stated choice of noncompact labels and measure, not a universal microstate entropy prediction of LQG.

## Exact one-puncture integral at the original area dispersion

At b=π+ε>π in the area Laplace transform and 0<r<ε on the static residue circle, set c=π+r, B²=b²−c², q=b−c. The independent colour integral factor is
```
 G_b(r)=∫₀∞ exp(−b√(1+s²)) sinh(cs) ds
       =[ b∫₀^c exp(−√(B²+y²))dy + c exp(−b) ]/B².         (1)
```
Indeed s=sinh t, tanh η=c/b, and `b cosh t∓c sinh t=B cosh(t∓η)`. The difference of the two shifted half-line cosh integrals reduces to `coshη ∫₀^η exp(−B cosh t)cosh t dt` plus `sinhη exp(−b)/B`; now set y=B sinh t. This keeps the lower endpoint s=0 as well as the macroscopic tail.

Uniformly for b close to π the expansion at q↓0 is
```
 G_b(r)=1/(2q)+(b/4)log q+c(b)+O(q |log q|).
```
For the constant, the extended y integral to infinity is `B K₁(B)` by the [modified Bessel integral](https://dlmf.nist.gov/10.32#E9); its expansion is `1+(B²/2)(log(B/2)+EulerGamma−1/2)+O(B⁴|log B|)` by [DLMF 10.31.1](https://dlmf.nist.gov/10.31#E1). Subtract the tail from c to infinity, `exp(−c)−(B²/2)E₁(c)+O(B⁴)` since c stays away from zero. The rational endpoint term `[b(1−exp(−c))+c exp(−b)]/B²` has constant `1/(4b)−(b+1)exp(−b)/(2b)` after its pole. The Bessel log contributes `(b/4)log(b/2)` in addition to `(b/4)log q`; together these give exactly (1)'s displayed c(b). The logarithm itself also follows directly from `exp[−b(√(1+s²)−s)]=1−b/(2s)+O(s⁻²)` at large colour; with area replaced by s, the integral is exactly `[1/q−1/(b+c)]/2` and has no logarithm.

## Positive tilt determined by the *actual* residue

Write D(x)=x/sin x and `H_b(x)=D(x)G_b(x)`. Exact static coefficients at fixed n are `2[x^(n−3)] D(x)^(n−2) G_b(x)^n`. Both factors have nonnegative Taylor coefficients, by the Euler sine product or the proved doubled-angle positive expansion. At r let a single puncture draw its insertion count j from the generating function `H_b(rv)/H_b(r)`. Its mean rH′/H is strictly increasing (variance under log r), ranges from zero to infinity, and equals one at a unique r=r_ε. Uniformly for r/ε bounded away from zero and one, integral differentiation gives `G′=1/(2q²)+O(1/q)`, `−∂_bG=1/(2q²)+O(1/q)` (the latter holds at fixed r). These bounds follow directly from the integrable O(s^-2) remainder in the large-colour expansion, including its first Laplace derivative. Hence
```
 r_ε=ε/2+O(ε² log(1/ε)),
 μ = z H_b(r_ε)/r_ε = z G_b(r_ε)/sin r_ε
   = 2z/ε² +(πz/(2ε))log ε +[2c(π)−(π/2)log2] z/ε
             +O_z((log ε)²).                                  (2)
```
The shift of r from ε/2 contributes only O(log² ε) to the leading angular pole because its inverse denominator r(ε−r) is stationary there. The sine versus r prefactor contributes O(1), which likewise does not change the stated coefficients.

Exactly, the nth contribution to the static grand partition is `2 r³ D(r)^(-2) μ^n/n!` times the probability that the sum of n independent insertion counts equals n−3. Two special counts omit the independent D factor, matching its true n−2 exponent. As ε→0 the ordinary single-count pgf tends to `1/(2−v)` near |v|≤1+η (η>0 fixed small), because `G_b(rv)∼1/[2(ε−rv)]`. It has limiting variance 2 and span one. The triangular-array Fourier local CLT at n−3 therefore gives `(4πn)^(-1/2)(1+o(1))` uniformly for n in [μ/2,2μ] as ε→0. To see this directly, the characteristic functions converge uniformly on the circle to a modulus strictly below 1 off the origin, and uniformly bounded third moments permit the Gaussian Taylor estimate at zero; the two exceptional counts have bounded moments and shift the mean by O(1). Outside the indicated range the elementary bound by one suffices against Poisson tails. Thus `log Ξ(b)=μ+O(log(1/ε))`, and the puncture-number law is asymptotic in total variation to Poisson(μ) conditioned on the allowed residue classes. In particular `(n−μ)/√μ` tends to the standard normal. Centering at the old 2z/ε² misses a logarithmically growing number of standard deviations. This is a quantitative distinction, not merely a change in a microscopic cutoff.

## Fixed shell, without a Tauberian assumption at the claimed precision

For each Q choose ε>0 so `μ(ε) · Ā(ε)=Q`, `Ā=−(∂_bG_b)(r_ε)/G_b(r_ε)`. Continuity and Ā=(2/ε)[1+O(ε log(1/ε))] give a choice `ε=ε₀[1+O(ε₀ log(1/ε₀))]`, `ε₀=(4z/Q)^(1/3)`, by the intermediate-value theorem. Choose an allowed integer n within a constant of μ. Under the same tilt, keep also the individual positive variable X=ε√(1+s²), not just insertion counts. The exact joint single-site transform comes from the positive measure on ds and j generated by `exp(−b√(1+s²))D(rv)sinh((π+rv)s)/H_b(r)`. As ε→0, the pair (X,j) converges to
```
 X ~ exponential of rate 1/2,           j | X ~ Poisson(X/2).
```
This follows by rescaling s or using G with b shifted by an O(ε) amount. All fixed joint moments stay bounded, since both scaled variables have uniformly bounded exponential moments in a neighborhood of zero. The two limiting variances are 4 and 2 with covariance 2, determinant 4: the area constraint and insertion constraint are not degenerate. The two sites without D have the same limiting law and bounded moments. The target scaled area εQ and insertion count n−3 are a bounded distance from their joint means; rounding n changes the scaled area target by O(1), not a macroscopic deviation.

For clarity, a uniform **continuous × lattice local CLT** is valid even for the fixed physical shell, whose scaled width is εδ. Let θ∈[−π,π] denote the angular insertion frequency and t∈R the X frequency. On each compact rectangle the joint characteristic functions converge uniformly and the limiting modulus is <1 except at the origin: conditional Poisson is nondegenerate and X has a continuous density. At high |t| there is a uniform C/|t| bound. Indeed the partial Fourier density in X (zero below ε), apart from the bounded `D(r exp(iθ))/(ε H_b(r))`, is `A exp(−bA)sinh((π+r exp(iθ))s)/s`, A=√(1+s²). Its total variation in X equals its variation along s≥0, plus the bounded endpoint jump. On [0,1] the apparent 1/s cancels analytically. Above 1 differentiate the two exponentials: the growing branch's log derivative in s is O(ε+s^-2), its modulus is ≤C exp(−c₁εs); A/s has derivative O(s^-3). The decaying branch costs O(exp(−c₂s)). Integration gives a uniform variation bound; likewise for the two exceptional sites. The full characteristic product is therefore integrable with exponentially small tail beyond any sufficiently large fixed |t|. At the origin the uniform cubic Taylor estimate, positive covariance determinant and inversion on R×[−π,π] give the joint density/mass `const/n ·(1+o(1))` uniformly for displacements O(1) from the mean. Integrating the density over width εδ yields probability comparable to εδ/n, **not** an unjustified extrapolation of weak CLT to a shrinking interval.

On that event the removed Boltzmann weight is between exp(bQ) and exp(b(Q+δ)). The single chosen n contribution consequently gives `log M≥bQ+μ−O(log Q)` by Stirling. The grand partition gives the reverse bound with O(log Q). Finally `Qε+2z/ε²` is stationary at ε₀: its displacement is exactly `2z(ε−ε₀)²(2ε+ε₀)/(ε² ε₀³)=O((log Q)²)`. Replacing ε by ε₀ in the next two terms of (2) costs at most the same. Since z/ε₀=u₀²Q^(1/3), the displayed fixed-window entropy follows, including the true constant at order Q^(1/3). In particular the shell width δ and projection onto a fixed allowed n-congruence class do not alter these coefficients.

The exact thermal mass-shell/endpoint algebra and stationary transfer use stock Lean `RotatingHorizonThermalArea` a13d70ad4d97 (in addition to the all-word area leaf 8b2ad9941c29); the contour, Bessel expansion and local-limit proof are analytic. No fully signed extensive rotating entropy or physical derivation of the assumed ensemble is claimed.
