[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What survives a joint late-clock measurement of volume and geometric energy density?

Use the original negative-exponential constraint, sign matching preserving the prepared volume e_j, τ in [T,HT], H>1, and its normalizable narrow positive-band packets as in the [crossover proof](lqc-joint-late-clock-volume-bessel-ladder.md). Write ρ=N⁻¹ΘN⁻¹ for the exact bounded [positive geometric density](lqc-full-late-geometric-density-distribution.md), not a classical substitution. X=T/τ is uniform on [1/H,1] in the postselected limit, β=c²/q and Δ=j/T². Both quantities below have their physical K inner product. This supplies an explicit sequential experiment where a microscopic number measurement and a finite-resolution semiclassical readout are different.

## One geometric angle controls both macroscopic observables

In any simultaneous j,T→∞ the conditional probability law of ρ alone converges weakly to the arcsine law of 2c²(1−cos b), b uniform on the circle. In the ultra regime Δ→∞, the joint semiclassical law of Y=(N−j)/Δ and ρ is

    (Y,ρ) ⇒ (β X² cos b, 2c²(1−cos b)),       b independent of X.

This does not declare a joint PVM at finite j. Precisely, an ordered bounded test exp(itY)g(ρ), in either order, tends to the characteristic-weighted expectation of the two displayed classical random variables, for g continuous on [0,4c²]. Products of smooth bounded volume and density filters therefore have the same classical statistics in either order. For example a finite-resolution density filter W(ρ) followed by the Y measurement gives limiting weighted joint probabilities with factor |W|². For the opposite order take a volume filter with bounded smooth Fourier-integrable profile f; the two filters commute asymptotically in norm. This is not a statement about first collapsing the wave to an exact lattice site.

To see the density law in these simultaneous limits (not an interchange of the fixed-state limits), use the physical-to-Fourier norm estimates of [the true moving-wave estimate](lqc-ultra-volume-clock-arcsine.md). Each temporal sign is approximated by F=exp(ijQ) with outward positive Fourier support up to o(1), uniformly in j. Its number weights below j/2 are O(T⁻⁴), because ‖(−i∂_b−j)F‖≤Cj/T². On k≥j/2 minus any fixed margin the Jacobi bonds of ρ/c² differ from one by O(j⁻²). Thus on these waves each fixed polynomial in the actual ρ differs by o(1) in vector norm from that polynomial in the bilateral operator c²(2−S−S*); the hard left boundary is never used on the good vectors. Compact spectral support gives the same result for any continuous g. The bilateral operator is multiplication by ρ(b)=2c²(1−cos b). The unit-modulus chiral amplitude makes its self term an angular mean. The opposite signs integrate to zero against the scalar gate by their O(j) frequency separation. No minimum relation between j and T is needed for this marginal.

For the full ordered test the Fourier translation is by t/Δ. Keeping the *true* phases in the translated correlation gives j[Q(b+t/Δ)−Q(b)−t/Δ]→tβX² cos b uniformly, without any j/T³ bound; the bounded smooth multiplier g(ρ(b)) does not affect the nonstationary estimate for opposite signs. Take uniform continuous approximation to remove smoothness of g. The translated multiplier changes by o(1). Equivalently the exact commutator [N,ρ] is bounded in norm by the two suprema of the physical Jacobi bonds times c². Hence [exp(itY),g(ρ)] goes to zero in norm by a polynomial approximation and the elementary telescoping/Duhamel bound for the bounded conjugation difference. These arguments also give arbitrary finite alternating products of bounded Fourier-integrable volume tests and continuous density tests: commute to one factor in each observable, then integrate the two-factor result. They specify a positive classical joint law, not merely its two marginals. Using [the genuine second moment](lqc-true-joint-volume-second-moment.md), uniform integrability for the square of Y and boundedness of ρ give the true symmetrized covariance and correlation limits by truncation:

    Cov(Y,ρ)→−β c² E[X²],         Corr(Y,ρ)→−E[X²]/√E[X⁴].

Thus the same geometric Fourier angle has opposite effects on the two observable readings. For a very narrow relative clock gate the correlation approaches −1; for fixed H>1 it is strictly between −1 and 0. These are normalized conditional measurements, not a classical equation of motion postulated for arbitrary volume profiles.

## Finite crossover: order matters, with a definite size and sign

Let Δ→s∈(0,∞) and measure the true ρ through one of two physical finite-resolution filters (separate yes/no experiments) with success Kraus operators

    W_low=I−ρ/(4c²),         W_high=ρ/(4c²).

Each is a positive contraction; its complementary Kraus is (I−W²)^{1/2}. Both have success probability tending to 3/8. For the actual lattice offset L=N−j, the mean *among successes* depends on which measurement is made first:

                                      W_low              W_high
    filter first, then read L     +(2/3)βs E[X²]     −(2/3)βs E[X²]
    read exact L, then filter          0                      0.

The lower-density filter therefore selects systematically larger subsequent volumes, and the upper filter the opposite, but projecting exact volume first erases this signed effect. Joint probabilities themselves need not be inferred from a Wigner-like quasidistribution.

Proof: in the bilateral Fourier picture the [actual centered trace-norm limit](lqc-clock-sideband-coherence-and-channel.md) is the mixture of v_z(b)=exp(iz sin b), z=βsX². Translated genuine ρ converges strongly to multiplication by ρ(b) because its Jacobi coefficients converge on every finitely supported sequence and are uniformly bounded. The filters are linear polynomials in ρ, have range one in volume, and bounded commutators with L. The actual offset second moment converges with uniform integrability. It follows, by cutting at |L|≤K, using at most one neighbor for each filter, then letting K→∞, that the filtered first moments converge as well. On the limit wave, L=−i∂_b and W(b)=(1±cos b)/2. The probability is ∫W²=3/8 and the unnormalized first moment is z∫W² cos b=±z/4: the term −i∫WW' is zero by periodicity. This gives the first line of the table, after mixing over X. For sharp number first, conditional on k the success probability for either filter is exactly 1/4+(a_{k−1}²+a_k²)/16 in the genuine measure (a₀=0). It tends to 3/8 uniformly in any moving finite offset neighborhood. The original unfiltered mean of L tends to zero, with uniformly integrable tails, proving the second line. In fact at crossover the limiting joint distribution for sharp volume first and any subsequent spectral bin of ρ tested weakly is the original Bessel-mixture lattice law times the density arcsine law. Approximate indicator functions at continuity boundaries if needed.

The same operational distinction persists at ultra volumes: the two smooth filters first select conditional macroscopic means ±(2/3)βE[X²]. If a microscopically exact volume is measured first and its value merely *reported coarsely afterward*, conditional ρ converges instead to the same arcsine law independent of the reported Y, by the local Jacobi moment proof and j/2 concentration. That operation is physically distinct from making a coarse Y measurement without resolving microscopic sites; norm convergence of commutators for smooth macroscopic filters does not equate them. This argument only treats j-preserving domains on the prepared trace, not arbitrary superpositions or every compatible self-adjoint extension.

Lean 4.37.1 LQCExponentialJointVolumeDensityExperiment.lean certifies the exact unequal-bond commutator, the two finite Fourier/filter moment triplets and the joint covariance algebra. Hilbert-space limit, strong Jacobi comparison and sequential measurement probabilities above are analytic.
