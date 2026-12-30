[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The universal matter-density balance is not a sharply peaked geometry: its full distribution

Take the genuine positive symmetric geometric density operator in the original constraint units,

    R=N⁻¹ Θ N⁻¹  on K=ℓ²(1/n),     0≤R≤4c² I.

This represents the quadratic geometric energy per volume squared as <NΨ,R NΨ>=<Ψ,ΘΨ>. It is also a bounded geometric observable on arbitrary Ψ∈K. It is not the unsymmetrized product N⁻²Θ: the two inverse-volume/kinetic orderings in the [gated Ward identity](lqc-actual-kinetic-potential-balance.md) need not coincide at a finite scalar time. For the same late smooth scalar gate and fixed matched state with arbitrary weak traces h_±, measure the actual PVM of R on Ψ, or on NΨ when the input is strict and the squared-volume weighting is desired. The complete conditional probability law converges in total variation to

    μ=Σ_n p_n μ_n,       μ_n(B)=<e_n,1_B(R)e_n>,
    p_n=Σ_σ |h_{σ,n}|² / Σ_{σ,k}|h_{σ,k}|²

for the unweighted measurement. For the strict NΨ measurement weight each summand by n² in both numerator and denominator. Indeed the finite-clock average of each integrable envelope e^{−as}w(s) of the true position rank-one density converges **in trace norm** to the diagonal operator with these weights. Prove this for finitely many signed traces by nonstationary integration at every unequal clock frequency, then pass to all weak traces in K using the two-sided propagation bound and the trace-norm rank-one difference estimate. For strict waves do the same after applying N. This is stronger than testing only polynomial density moments, and gives the actual relational probability rather than an abstract extension label.

## Exact spread and continuous spectrum of the true density

In the original orthonormal number basis R/c² has diagonal 2 and upper/lower links −a_n with

    a_n=(2n+1)/(2√[n(n+1)]),   a_n²=1+1/[4n(n+1)],     n≥1,  a₀=0.

Staggering sends R to 4c²I−R and e_n is a staggering eigenvector. Hence **every** μ_n and every limiting mixture above is symmetric about 2c². Its mean is exactly 2c², and its variance is c⁴Σ p_n v_n with

    v₁=9/8,       v_n=2+1/[2(n²−1)] for n≥2.

This follows by taking the norm squared of (R−2c²)e_n, retaining the true first nonzero row. In particular

    9c⁴/8 ≤ Var_μ(R) ≤ 13c⁴/6.

The two bounds are attained with sharp prepared n=1 or n=2 under a volume-preserving reflecting law. Thus across all allowed domains the midpoint in the bulk kinetic-potential balance is a precise mean, **not** an arbitrary narrowing of the density distribution. There is no implication of a sharply classical value at that mean. This conclusion concerns a tested positive geometric density PVM, not the difference of two independently measured noncommuting energy distributions.

For completeness the true operator has simple, purely absolutely continuous spectrum [0,4c²]. Here is a direct finite-tail proof that does not infer the continuum from finite-volume eigenvalues. After staggering, shifting and rescaling, consider the real half-line Jacobi matrix J with zero diagonal and positive links a_n. The perturbation since a_n−1=O(n⁻²) is summable. Cut it off in *coefficients* at n=L, keeping the entire infinite free tail, to form J_L. Then J_L→J in norm. For λ=2 cos θ in any compact interior subinterval, the free two-by-two transfer and all its integer powers and inverse powers are uniformly bounded. With a formal test ghost a₀=1 the recurrence at each physical site has transfer [[λ/a_n,−a_{n−1}/a_n],[1,0]]. After conjugating by successive free transfer powers, the corresponding real matrices differ from I by at most C(|a_n−1|+|a_{n−1}−1|). The convergent product and its inverse are uniformly bounded, and its finite products converge uniformly on that compact λ set. Consequently the right Jost vector from exp(−inθ) in the free tail has first two coefficients f₁,L and f₀,L converging uniformly to f₁ and f₀. The one changed junction coefficient at L costs O(|a_L−1|) in the same estimate. The discrete Wronskian gives −Im(conj(f₀,L) f₁,L)=sin θ and hence −Im(conj(f₀) f₁)=sin θ, so f₀ does not vanish there. For Im z>0 the decaying free root is the one approaching exp(−iθ); the resolvent at e₁ of J_L is −f₁,L/f₀,L by the first-row inhomogeneous equation. This finite perturbation of the infinite free tail therefore has continuous spectral density sin θ/(π|f₀,L|²) in the open band by the ordinary scalar Stieltjes inversion, with uniform convergence on compact subintervals. Norm convergence of the operators gives weak convergence of their e₁ measures; testing continuous interior functions proves the limit density is sin θ/(π|f₀|²), strictly positive there. The genuine e₁ is cyclic since every a_n>0, and all other number-state measures are squared orthogonal polynomials times its measure.

The [true positive form and the staggered upper bound](lqc-actual-kinetic-potential-balance.md) exclude spectrum beyond the closed band. R cannot have a zero eigenvector: its form sets *every* original Θ difference to zero on N⁻¹f, which then must be constant (and a nonzero constant is not in K). The upper endpoint likewise has no eigenvector by staggering. A singular measure supported on just two endpoints would be atomic, ruling out any remaining singular spectrum. No elliptic-function continuum comparator was inserted in the volume recurrence.

Finally, if the limiting number weights themselves escape to n→∞ in a subsequent preparation limit, the density laws converge weakly to the arcsine law of 2c²(1−cos θ), θ uniform on a circle. For every fixed power of R the diagonal moment at e_n sees only finitely many true neighbors, all with a_{n+k}→1; the limit is the corresponding whole-line constant-coefficient Fourier integral. Compact spectral support and polynomial approximation give the claim. This is an **iterated** high-volume/late-clock limit for general preparations, not yet a uniform two-limit assertion for arbitrary input profiles. In particular the high-volume spread tends to 2c⁴ rather than zero. The bounded observable on Ψ is approached by the [actual two-sided spectral packets](lqc-physical-wave-from-true-signed-spectrum.md) for each fixed scalar gate; the N-weighted version uses strict packet control.

Lean 4.37.1 LQCExponentialActualGeometricDensityLaw.lean checks the actual neighbor normalization, exact finite-volume variance and all-n bounds including the true endpoint, plus the staggered and bulk identities. Full spectrum, Hilbert-scattering clock averages and probability-law convergence are analytic proofs.
