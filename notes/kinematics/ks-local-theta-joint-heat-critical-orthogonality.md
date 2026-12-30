[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Joint local graph limit: actual projected AL heat packets show two finite-SNR orthogonality points

The preceding local unmarked theta test established the nested heat limit at fixed geometric size ε, with connection separation D∼ε³. We now remove the restriction on heat being much narrower than that separation: in the true simultaneous scaling s=r ε⁶, r>0 fixed, the complete compact Gauss projected overlap has an explicit finite polynomial correction. For the physical fixed triangle ratio κ=2, there are at least two exactly bracketed positive r where the limiting overlap is zero and optimal equal-prior single-copy discrimination tends to perfection, even though the center separation is only of the same order as the packet width. This is a consequence of the genuinely required all-nonzero-spin filtering, not the result for ordinary unfiltered Gaussian states.

## True AL overlap and local gauge reduction

Keep the same actual small geodesic theta graph and opposite closed-de-Sitter slices α versus 1−α, b=α(α−1), a=b(2α−1)/3, with b,a nonzero. Choose the stem gauge so the graph transport triples are (1,U₁,U₂⁻¹). The leading logs of the last two links are b ε² K and −b κ² ε² I. At scale ε³ their differences are d=(0,2a(I−J),−2aκ³(J−K)). From the exact compact Gauss overlap, the relevant relative common vertex multiplication is order ε³ and relative adjoint rotation is order ε (two independent leading axes fix it). The actual compact overlap is an integral of three factors Δ²p_(2s) evaluated on the mismatches. In the physical joint scaling s=r ε⁶, rescale translation t by ε³ and rotation ω by ε. The limiting Euclidean mismatches are d plus the linear tangent space
     L={(t,t+bω×K,t−bκ²ω×I): t,ω∈R³}.
Both center norms have d=0 and the same limiting L. Convolution produces Δ² rather than Δ because a single h_s=(−Δ)p_s occurs on each link in each wavefunction.

Here dominated convergence can be proved uniformly over the six rescaled variables. For relative rotation away from identity by fixed angle (modulo the two SU2 center lifts), the two independent leading axes give at least one mismatch ≥ c ε²; the corresponding differentiated heat kernel bounds are exponentially small in ε⁻². In a small neighborhood of these lifts, the sum of squared mismatches is bounded below by c ε⁶(|t|²+|ω|²)−C ε⁶ in rescaled coordinates: the leading rotation of the two independent logs has smallest singular value bounded away from zero after dividing by ε², and the stem controls common translation. The local connection expansions and BCH remainder are uniform on bounded rescaled sets and the derivative heat Gaussian bound gives an integrable polynomial-Gaussian majorant on expanding coordinate sets. Haar Jacobians tend to a common constant; the shrinking Gauss volume contributes factor ε¹² (three translation scales ε³ and three rotation scales ε). Each Δ² heat kernel contributes ε⁻²¹ in dimension three, so the common ε⁻⁵¹ factor in cross and norm cancels. The two SU2 center lifts give identical factors. The flat normal-space normalization is strictly positive by its momentum-space expression, even though individual differentiated kernels can change sign. There are no extra unmarked graph permutations.

Fourier transform the Euclidean Gauss overlap: integrating over L imposes normal momenta p₀+p₁+p₂=0 and K×p₁−κ² I×p₂=0. With q=κ² these are exactly
 p₁=(−q z,0,v), p₂=(w,0,z), p₀=(qz−w,0,−v−z),
and d·p=2aκ²(κ−1)z. The normalized overlap thus converges to
  C(r) = [∫ Π_e |p_e|⁴ exp(−2r Σ|p_e|²) cos(2aκ²(κ−1)z) dz dv dw] /
         [∫ Π_e |p_e|⁴ exp(−2r Σ|p_e|²) dz dv dw].
Jacobian of the linear normal basis is constant and cancels. This is a full joint limit on actual AL projected graph temperatures, not a saddle-only extrapolation.

## Exact finite calculation for κ=2

Put u=v+z/2, v'=w−qz/2. Then Σ |p_e|²=2[u²+v'²+(3/4)(q²+1)z²]. Rescale (u,v',z) by 2√r to get e^(−u²−v'²−c z²), c=51/4 for q=4. Four times each squared p_e is respectively
 65z²+4u²−4uz, 20z²+4v'²+16v'z, 17z²+4u²+4v'²+4uz−16v'z.
Expand the square of their product. The normalized Gaussian moments over u,v' give (irrelevant common factor suppressed)
 Q(z)=30525625 z¹²/256−312375 z¹⁰/256+24281699 z⁸/1024−606747 z⁶/256
       +697089 z⁴/256+4845 z²/16+135/8.
The actual conditional moment integral is nonnegative, although some polynomial coefficients are negative. The Lean finite expansion independently generates all seven coefficients after multiplication by 4⁶·2⁶. For Fourier angle Ω=aκ²(κ−1)/√r, set X=Ω²/(4c)=16a²/(51r). Fourier-transform each z^(2n) term by (-1)^n H_(2n)(√X)/(4c)^n times exp(-X), using physicists' Hermite polynomials. The same Lean leaf computes the polynomial from exact integer coefficients and factorial ratios. The normalized overlap is
 C(r)= e^(−X) P(X)/48182075532,
 P(X)=27040000X⁶−888792000X⁵+10833361164X⁴−57415128804X³+
       140304261321X²−157112295948X+48182075532 .
It is not simply exp(−X). Lean certifies signs P(4679/10000)>0>P(4680/10000) and P(48859/10000)<0<P(48860/10000), guaranteeing at least two distinct positive roots by continuity (numerically X≈0.46797146149 and 4.88592041736; exact uniqueness/all-other-roots classification is unnecessary here). For either root X*, set r=16a²/(51 X*)>0. Then in the ε→0 joint scaling s=r ε⁶, the two normalized full-support AL wavefunctions become asymptotically orthogonal and the physical single-copy Helstrom error [1−sqrt(1−|C(r)|²)]/2 tends to zero. For other fixed r the same formula gives its limiting value. At r→0 after the joint limit one recovers the prior exponential scale as log polynomial is subleading in X. Removing the Laplacian factors would instead give exactly exp(−X), with no finite positive zero.

The color of this result is a finite-width, full-support, unmarked Gauss/spatial-diffeomorphism AL state experiment. It is not a claim that the quantum Hamiltonian chooses these packets or that all possible physical observables have this distinguishability. Actual local geometry, compact gauge asymptotics and continuum Fourier argument are analytical; the full conditional Gaussian polynomial, Hermite transform coefficients, and exact rational zero brackets have a separate Lean finite certificate.
