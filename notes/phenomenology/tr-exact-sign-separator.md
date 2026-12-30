[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete original-tape classification of perfect extension discrimination

For the original 4n mLQC-I quantizations let a,b∈(0,2] denote their respective **lowest positive orders of the negative gravitational Bessel towers**, so their levels are −(a+2m)² and −(b+2j)². In particular a=2 is the vertical extension. Let P_a,P_b be the projections onto the full corresponding negative subspaces. We characterize the **same normalizable geometric tape** being entirely b-negative and entirely a-positive; no negative-frequency scalar state is constructed. The [operator gap and ultraviolet essential norm](tr-sign-projection-gap.md) alone did not imply who realizes the gap at arbitrary phases.

Set d=(a−b)/2 (−1<d<1). Then
```
 dim(Ran P_b ∩ ker P_a) = 1 if a−b>1,     0 otherwise.
```
Swap a,b for the opposite sign. At a−b>1 there is an explicit unnormalized tape in the **true source negative orthonormal basis** Φ_j=√(2bⱼ)J_{bⱼ}, bⱼ=b+2j:
```
 v = Σ_j c_j Φ_j,
 c_j=(−1)^j √bⱼ (b)_j (1−d)_j/[j!(b+d)_j].
```
The vector is in the full target scalar-positive space, not just an approximate dark response at finitely many energies or a formal series of distributions. Its positive spectral amplitude in that target theory, up to a nonzero k-independent normalization/phase, is
```
 F_v(k)=N_a(k) |Γ((b+ik)/2)/Γ((a+ik)/2)|²,     k>0 ,
```
where N_a is the actual Stone factor of the extension with lowest order a. Thus the positive readout can itself be prepared/specified spectrally; it is not merely the assertion that an abstract index is nonzero.

## Construction by two convergent Beta integrals
For a≠b cross-tower overlaps come from their exact Wronskian: apart from a common nonzero phase and the row normalization, simultaneous orthogonality to the whole a tower is precisely vanishing of the following even meromorphic function at z=a+2m:
```
 G(z)=Σ_{j≥0} (−1)^j c_j √bⱼ/(bⱼ²−z²).
```
It converges locally normally off its simple poles for c∈ℓ² by Cauchy–Schwarz. Put
```
 Q(z)= Γ((b−z)/2) Γ((b+z)/2) / [Γ((a−z)/2) Γ((a+z)/2)] .
```
This has exactly those target zeros and exactly the source poles. For 0<d<1 and initially |Re z|<b, write x=(b−z)/2, y=(b+z)/2. The product B(x,d)B(y,d)/Γ(d)² is Q(z). Split the integral over the unit square into t≤s and s≤t. On the first triangle put t=su; the integrand becomes s^(b−1)u^(y−1)(1−s)^(d−1)(1−su)^(d−1); the other triangle interchanges x and y. Expand (1−su)^(d−1) into its binomial series. For real x,y>0 all terms are nonnegative, and then extend holomorphically in z. The u integral gives 1/(j+y)+1/(j+x), and the s integral is B(b+j,d). Thus
```
 Q(z)=[4Γ(b)/(Γ(d)Γ(b+d))] Σ_{j≥0}
      bⱼ (b)_j(1−d)_j /[j! (b+d)_j (bⱼ²−z²)] .
```
This converges normally off the poles, since each late term is O(j^(−1−2d)); meromorphic continuation proves it everywhere else. For the c_j displayed above, G is a nonzero multiple of Q and hence zero at *each* target bound order. Their sizes are asymptotic to a nonzero constant times j^(1/2−2d), by the ratios of actual Gamma functions. They belong to ℓ² exactly for d>1/2; the equality case has logarithmically divergent norm. For d>1/2 the target positive transform is obtained by applying the exact single-mode Bessel-to-positive transfer formula term by term in norm, locally normally in k. This replaces z by ik in G and multiplies by the common N_a(k); it gives precisely the stated Gamma amplitude.

## No additional or missed separating states
Suppose c∈ℓ² achieves exact separation, with either sign of d, a≠b. Then G has the necessary target zeros. H(z)=G(z)/Q(z) is entire and even, since G is even, each potential simple pole of Q only cancels one of G, and at each simple zero of Q the numerator vanishes. We show H must be constant; this is the step excluding a different sequence of coefficients at the marginal threshold.

Take radii R→∞ on a fixed translated spacing-two grid bounded away from both positive pole/zero grids (a+2m,b+2j), and away from their full real periodic extensions. Uniformly on |z|=R one has
```
 |G(z)| ≤ ‖c‖₂ [Σ bⱼ/|bⱼ²−z²|²]¹ᐟ² = O(R⁻¹ᐟ²).
```
Indeed |bⱼ²−z²|≥|bⱼ²−R²|. In R/2≤bⱼ≤2R the squared bound is C R⁻¹Σ(bⱼ−R)⁻²=O(R⁻¹); the two remaining ranges each contribute O(R⁻²). On the same circles |Q(z)| is bounded **below** by c R^(−2d). By evenness take Re z≥0 and reflect the negative-argument Gamma ratio:
```
 Q(z)=Γ((b+z)/2)/Γ((a+z)/2)
      ·Γ(1+(z−a)/2)/Γ(1+(z−b)/2)
      ·sin[π(a−z)/2]/sin[π(b−z)/2].
```
The first two ratios are each asymptotic in modulus to (R/2)^(−d), uniformly by the Gamma-ratio asymptotic in a fixed sector away from the negative axis. The sine ratio is uniformly bounded above and below when |Im z|≥1; when |Im z|≤1 then Re z differs from R by O(1/R), so the chosen radial grid again bounds the ratio away from zero and infinity. Therefore |H(z)|=O(R^(2d−1/2)) on these radii. Since 2d−1/2<2, Cauchy's estimate annihilates every Taylor coefficient of degree ≥2; evenness removes the linear term. Thus H is constant.

If the constant is zero, each residue of G gives c_j=0. Otherwise comparing the residues of Q at z=bⱼ fixes c_j up to the common constant. For either sign of d in (−1,1)\{0}, use Γ(d−j)=(−1)^jΓ(d)/(1−d)_j; it gives exactly the coefficient sequence above, of order j^(1/2−2d) with nonzero prefactor. Hence no nonzero ℓ² tape was possible unless d>1/2. For d=0 the two extensions coincide and the assertion is immediate. This proof is independent of assuming a Fredholm-index classification.

## Operational outcomes and scope
* For |a−b|>1 the two sign projectors have norm gap one, attained in exactly one direction (up to global phase), with its side selected by the larger lowest order. For |a−b|<1 their norm gap is strictly smaller than one: the essential norm is abs(sin(π(a−b)/2))<1 and an isolated spectral point ±1 for P_a−P_b would give a forbidden exact separating state. For |a−b|=1, the essential norm equals one but neither intersection has a nonzero normalizable state. **Perfect single-tape separation and arbitrarily good separation are different** at this endpoint.
* In the separating positive scalar state the high-k density is proportional to k^(1−4d), with no cancellation, since N_a(k)²∼k. Thus its positive clock-frequency moment of order m exists precisely for m<4d−2, diverging logarithmically at equality. For 1/2<d≤3/4 the state is entirely scalar-positive but its mean scalar frequency is infinite. The frequency variance never exists on this family since d<1. The low-k behavior has no competing infrared divergence.
* These exact all-pair statements refer to measuring the sign of the same **kinematic original gravity** preparation under different extensions, or equivalently to whether the other quantization retains any positive scalar amplitude. They are not a process by which an individual cosmological evolution changes its extension.

**Verification boundary.** Wronskians, meromorphic growth, Beta/contour interpolation, norm convergence and the full classification are analytic proofs. The stock leaf records actual all-index coefficient mechanics and the mass ratio determining the sharp marginality, not a full formal Gamma or Hardy-space kernel.

Stock Lean 4.37.1 ThiemannSignSeparatorSequence f31b8099f5792df454a8782574cba64a624b401935908d1a6e639c67d3c5c1ab verifies the true all-j Pochhammer recurrence, the two paired Beta fractions and the normalized first jet 1+(1−4d)/j of the squared coefficient ratio.

## Constructing the exceptional tape and a genuine high-moment tradeoff near the vertical wall
Take old vertical a=2 and b=κ↓0 on the newborn side. Let e=Φκ, P=P_vertical, Q the new deep negative projection omitting e, and p=‖Pe‖². From the actual even old tower,
```
 p=(16κ/π²)sin²(πκ/2) Σ_{m≥1} 2m/(4m²−κ²)²
  = (ζ(3)/2) κ³ + O(κ⁵).
```
The Taylor error in the sum is uniformly bounded by Cκ²Σm⁻⁵ for 0<κ≤1, and sine squared has its usual second-order remainder. Let δ=‖P−Q‖=O(κ) and T=P−PQP on Ran P. Then ‖T‖=‖(1−Q)P‖²≤δ²; this is a norm estimate on the **true** projections, not a spectral Taylor approximation. The compensator g∈Ran Q solving Pg=Pe can be reached through the actual projectors:
```
 g_m=Q Σ_{j=0}^{m−1} T^j Pe,     P(e−g_m)=T^mPe,
 ‖g−g_m‖ ≤ δ^(2m)√p/(1−δ²).
```
In particular already g₁=QPe approximates g to O(κ⁷ᐟ²) in the original tape norm. Since (1−δ²)‖g‖²≤p≤‖g‖², the exact separator v=(e−g)/√(1+‖g‖²) has squared infidelity with e equal to (ζ(3)/2)κ³+O(κ⁵).

There is an even closer comparison **inside the old physical scalar space**. Let f=(1−P)e/√(1−p), the ordinary conditional output of the newborn. Both f and v are old-positive. Their difference in norm is O(κ⁵ᐟ²): before normalizing e−g differs from (1−P)e by −(1−P)g, whose norm is ≤δ‖g‖; both norms tend to one. Equivalently their squared fidelity is 1/[(1−p)(1+‖g‖²)]. Nevertheless the scalar-frequency moment of order s is finite for f iff 0<s<2, by the exact single-mode transfer, while for v it is finite iff 0<s<2−2κ by its Gamma profile (for κ<1). Thus making the gravitational sign *perfectly* distinguishable, by a vanishing correction between two genuine old-physical states, loses the whole nonempty interval of high moments [2−2κ,2). No nonunitary clock evolution or alteration of the old theory is involved.

The full finite-step residual identity and its geometric contraction, plus the normalized conditional fidelity, are pinned stock proofs in ThiemannThresholdPreparation 44b1f4e4b1e48dfff2951d22512fd4ddc09a6b518b502ebb79263654e9de0925. The concrete Schur/Bessel contraction and moment estimates remain analytic.

## The sharp geometric-volume cost of perfect discrimination
The same explicitly separating state has a **different** moment threshold for the unbounded *geometric volume* |ν|=4n, not the scalar frequency. At its displayed preparation clock its positive p-th volume moment is finite exactly for
```
             0<p<p_* = min(2b, 2d−1)=min(2b,a−b−1).
```
Equality diverges. No other scalar clock on this nonzero a-positive state has **any** positive volume moment, by the earlier weighted two-clock theorem. This associates the unique perfect sign readout with a definite original position-space preparation and its measurable tail.

Derivation directly on the tape: write α=1/γ>0, P=α(1+z)/(1−z), u=arsinh P on the original right-half-plane branch, η=−e^(−2u), and H(η)={}_2F_1(b,1−d;b+d;η). Up to a nonzero constant,
```
 Σ_{n≥1} √n v_n z^(n−1)
    = (1−z)^(−2) e^(−bu)/√(1+P²) · [bH(η)+2η H′(η)] .
```
This follows from the true Laguerre row at order b+2j times the square-root normalized bound coefficient; the second √(b+2j) gives the derivative term, not just H. Convergence on |z|<1 follows either from ℓ² tape convergence and the bounded evaluation norm (Σ n|z|^(2n−2))¹ᐟ² or from Re u>0. At z=1, η vanishes to second order, H(0)=1 and the resulting nonzero leading singularity is (1−z)^(b−1); here 0<b<a−1≤1, so it is never an analytic polynomial term. On the two distinct unit-circle walls ζ±=(±i−α)/(±i+α), P=±i, u=±iπ/2+O((1−z/ζ±)¹ᐟ²), with a nonzero leading square-root coefficient. In particular η→1, with 1−η comparable to that square root, and cosh u=√(1+P²) has a simple zero in the local square-root coordinate. The Gauss connection expansion is an analytic term plus (1−η)^λ times an analytic term nonzero at 1, λ=(b+d)−b−(1−d)=2d−1∈(0,1); its nonzero coefficient is Γ(b+d)Γ(−λ)/[Γ(b)Γ(1−d)]. Thus H′ has a singularity of order λ−1. Including the actual Laguerre prefactor gives a wall exponent (λ−2)/2=d−3/2 in the generating function, not the exponent of a single isolated Bessel row.

These are the only singularities on the convergence circle: away from z=1,±walls, the chosen square root/base continues across it locally; η on |η|=1 away from 1 is a regular point of H. Local algebraic expansions at the three points and the binomial/Gamma coefficient transfer give the original
```
 v_n = A n^(−1/2−b) + n^(−d)[B₊ ζ₊^(−n)+B₋ ζ₋^(−n)] + O(n⁻¹) ,
```
with all three displayed coefficients nonzero (absorb fixed index offsets in B±). At the GR point the next term in √n v_n gains one power; at a wall the undifferentiated regular hypergeometric contribution is at worst inverse square root, giving the stated n⁻¹ normalized remainder. One can obtain the bound by taking the next finite Puiseux terms and applying the same local cut/derivative coefficient argument as in the prior signed-strip audit. Walls may cancel on a subsequence but cannot cancel the moment obstruction: the respective phase factors ζ₊,ζ₋ and 1 are pairwise distinct for fixed finite γ>0. The mean-square Cesàro limit of the leading finite phase combination is the positive sum of squared magnitudes (also at the GR/wall tie). Summing at the critical exponent then diverges logarithmically. The largest retained leading exponent always has decay slower than n⁻¹ since d<1; this controls the remainder, including at the borderline.

The resource cost is sharp **over all extension pairs**: at fixed a, the optimal threshold over admissible b is 2(a−1)/3, attained only at b=(a−1)/3. Globally its maximum is 2/3 at a=2,b=1/3, where the GR and wall thresholds coincide. Thus **no perfectly distinguishing normalizable tape at any clock can have even a finite 2/3-power of original volume**, but powers arbitrarily close to 2/3 from below are possible at the one preparation clock. The extremizing state still has finite mean scalar frequency (its scalar moment cutoff is 4/3); geometrical and clock-frequency moments are not interchangeable. Entire statement concerns the all-state sign separator classified above for this one specified model. The hypergeometric connection/transfer and general two-clock theorem are analytic, not a full formal kernel result.

Stock 4.37.1 ThiemannSeparatorVolumeCost 5325ed35feca468dcddf256f6189f0bd06707e60bcd47f16d45f28bf40e428a7 checks the unique optimizing point and the universal boundary given the two actual exponents, not the analytic derivation of the exponents.

**Independent absolute coefficient at the optimal tie.** With γ=1, a=2, b=1/3, d=5/6, retain the explicit unnormalized c_j exactly as printed (including c₀=√b). Here ζ±=±i, λ=2/3. The true generating function has multiplicative constant −2√2α in the previous convention. The GR coefficient has magnitude √2·4^(−1/3)/[3Γ(2/3)]. At either wall |1−ζ|²=2 and |u−u_wall|~√2 |1−z/ζ|¹ᐟ². Its differentiated Gauss coefficient contains λ·abs[Γ(b+d)Γ(−λ)/(Γ(b)Γ(1−d))]=Γ(7/6)/Γ(1/6)=1/6. Thus the magnitude of each wall coefficient in v_n is √2/[6Γ(2/3)]. Squaring the three distinct leading phases yields the exact raw dyadic critical moment
```
 lim_{M→∞} Σ_{n=M}^{2M−1} n^(2/3)|v_n|²
     = log(2)[1+2·4^(−2/3)]/[9Γ(2/3)²] = 0.07533900908… .
```
For normalized |ν|=4n moments multiply by 4^(2/3)/Σ_j|c_j|². As a focused check, direct coefficient extraction of the *full* generating function on an interior Cauchy circle gave 0.075599, 0.075404 and 0.075355 for M=128,512,2048, respectively, with no three-wave ansatz in the numerical extraction. This confirms the tied-wall sign/absolute normalization independently of just fitting a decay exponent.

For the threshold obstruction an alternative to phase averaging needs only **two or three consecutive actual sites**, at any fixed γ. After multiplying out the common asymptotic n power, let Z_n=A+Bζⁿ+Cζ⁻ⁿ. At a GR/wall tie,
Z_{n+2}−(ζ+ζ⁻¹)Z_{n+1}+Z_n=(2−ζ−ζ⁻¹)A≠0. In the wall-dominated case Z_{n+1}−ζ⁻¹Z_n=(ζ−ζ⁻¹)Bζⁿ has constant nonzero modulus. The asymptotic o(1) errors do not change these lower bounds on each sufficiently late block. For example the three-coefficient moduli are bounded by 1,2,1, so with per-site error ε the sum of three squared measured amplitudes is at least (L−4ε)²/6 when the recovered carrier magnitude is L≥4ε. Summing with the harmonic critical weight proves divergence even without any irrational-rotation assumption. Exact arbitrary-phase recurrences, carrier nonvanishing and the quantitative error-stable lower bound are kernel-checked: ThiemannVolumeCarrierExtraction 55e3516d15361f171aa698bb81e2ae0eb15436e7f822a5a543c7ba99166da8d5.
