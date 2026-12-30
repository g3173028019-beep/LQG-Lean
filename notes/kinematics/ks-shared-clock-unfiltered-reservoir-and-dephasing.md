[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No local spectral filters: a simple real QSD preparation supplies a reliable shared clock, with computable loss of probe coherence

This concerns the CP14 single homogeneous scalar with one equal lapse on q+1 genuine disjoint nondegenerate QSD stars. The regular limiting squared-clock is (q+1)(L₀+L₁+...+L_q); the full local L is the symmetric part of the original QSD-I forward word T−Hᴱ with its normalized ordinary volume sandwich, not the separately ordered QSD-II symmetric prescription and not the Master density. Star 0 is observed. This packet removes the need to prepare each other star in an unknown local positive spectral projector, and derives what their finite number of genuine energy fluctuations does to its relational quantum evolution. No angular amplitude is switched off.

## An unfiltered, physically constructible gravity packet

Fix the actual regular tetrahedral old closure datum. At any chosen wedge α the normalized one-new-arc component h=P_α LΩ is nonzero, with Ω the old unexcited normalized angular root. Write w=h/μ, μ=||h||. Each spectator is placed in the same literal two-history superposition ζ=(Ω+w)/√2 **before** any spectral sign decision. The zero-grade and one-grade diagonal entries of L vanish because it raises/lowers by one and two. Hence the expected squared-clock energy is exactly μ>0, without any Lorentzian kernel dropped. More importantly its variance v is strictly positive even without knowing any mixed Lorentzian tensor: on a different wedge β the grade-one part of (L−μ)ζ is P_β LΩ/√2. The shifted one-arc input cannot end in grade one in one step. At the surrounding regular data all six Euclidean wedge differences are nonzero by the tetrahedron (the two complementary coframe columns differ). Thus v≥||P_β LΩ||²/2>0. Let M>||L||; the true one-star spectral variable is supported in [−M,M]. No claim that ζ has only positive energy, is a one-star eigenvector, or uses exceptional spectral tuning is needed.

Let S denote the sum of the spectator L_i. In ζ^⊗q its q spectral factors are independent identical bounded real variables, mean μ, variance v. Choose one smooth reserve cutoff η_q(S) between zero and one: zero for S≤qμ/2 and one for S≥3qμ/4. The all-star preparation can use this ONE commuting gravitational reserve filter, not q independent positive filters. Since its rejected weight is ≤P(S<3qμ/4)≤exp(−qμ²/(32M²)) by the bounded-variable concentration inequality, the retained squared norm tends exponentially to one. Equivalently first prepare all the simple unfiltered packets and take the one **total** positive-frequency projection on the joint state: that projection changes any normalized probe input by at most sqrt(P(S<qμ/2)) when qμ/2>M. The two preparations need not be identical, but their trace distance tends to zero exponentially, uniformly in probe input, also with a passive entangled reference. On the reserve-filtered state the positive square root is exact for *every* probe sector even though no local positivity restriction is imposed. Thus the previous pair yielding opposite signed area drifts works with genuine simple spectators with an exponentially likely common preparation. The same uniform-in-s commutator proof directly applies on the smooth reserve preparation for qμ/2>M+2BM/c. Trace-distance closeness alone does not transfer an unbounded area mean to an unsmoothed sharp state; the drift conclusion here is for the smooth preparation.

## Exact channel and what the classical clock limit is

For the attained reserve distribution ν_q (the product sum law reweighted by η_q² and normalized), tracing the other stars on positive frequency gives the exact probe channel
    Φ_q(τ)(ρ)=∫ exp(−iτ K_s) ρ exp(iτ K_s) dν_q(s),
    K_s=√(q+1)[√(s+L)−√s],
where a common spectral phase of the spectators cancels in the reduced channel. No sharp reservoir energy or partial-trace Markov approximation is assumed. All operators in K_s are functions of the *same actual* full probe L. In particular any probe energy projector has conserved probability, but the off-diagonal phase is an average, not its value at the mean energy.

Put a=1/(2√μ). At fixed compact τ the channel converges to evolution by aL, not by √(L₊): a subsystem in a positive common frequency can sample even locally negative L. There is a dimension-independent, explicit first correction, with the interaction picture taken against exp(−iτ aL):
    Φ_q^I(τ)(ρ) = ρ − iτ[H₁,ρ]/q
       − τ² v [L,[L,ρ]]/(32 μ³ q) + O_T(q^(−3/2)),
    H₁ = (1/(4√μ)+3v/(16 μ^(5/2)))L − L²/(8 μ^(3/2)).
The norm of the remainder is for unit trace norm, uniform also with arbitrary passive ancilla. This follows directly by unitary-commutator estimates, not a claim about an unobserved reservoir entropy.

For details write δ=s/q−μ. Its unreweighted mean vanishes, second moment v/q and fourth moment m₄/q³+3(q−1)v²/q³; hence E|δ|³=O(q^(−3/2)). Smooth reserve reweighting alters bounded moments by exponentially small amounts. On the reserve s≥qμ/2 the scalar square-root Taylor expansion is uniform across the entire spectrum |x|≤M:
    K_s = a_s L − b_s L² + O(q^(−2)),
    a_s=√(q+1)/(2√s),      b_s=√(q+1)/(8s^(3/2)).
Constant bounds depend only on μ,M for qμ/2≥2M. Expanding (1+δ/μ)^(-1/2) on the compact retained interval gives
    E(a_s−a) = [1/(4√μ)+3v/(16 μ^(5/2))]/q + O(q^(−3/2)),
    E(a_s−a)² = v/(16 μ³ q) + O(q^(−3/2)),
    E b_s = 1/(8q μ^(3/2)) + O(q^(−3/2)).
Here the middle notation means the EXPECTATION OF THE SQUARE, not the square of the expectation. Expanding the commutator evolution generated by (a_s−a)L−b_s L² at each retained s yields the stated coefficient and remainder: the expected third power of its norm is O(q^(−3/2)), and all omitted cross terms between linear jitter and b_s have that order or smaller. Commutators on trace class have norm ≤2||operator||; tensoring a reference changes none of the bounds. This is a non-Markovian, quadratic-in-time leading effect of a conserved reservoir spread.

## A nontrivial operational regime survives the reservoir limit

For the longer time τ=t√q, work in the same interaction picture. Let Z_q=(S−qμ)/√q. Its law converges to a real centered Gaussian with variance v (the exponentially rare removed reserve tail does not alter that law). On the retained band,
    √q (K_s−aL)=−Z_q L/(4 μ^(3/2)) + error
with expected operator-norm error O(q^(−1/2)) by the second-moment bound and the uniform scalar Taylor residual. At every fixed t the reduced probe channel therefore converges in the interaction picture to the random unitary
    ρ ↦ E_Z [ exp(i tZ L/(4 μ^(3/2))) ρ exp(−i tZ L/(4 μ^(3/2))) ].
Convergence is uniform in unit trace norm and with ancillary systems: couple the centered spectral variable to the limiting Gaussian in W₁ (weak convergence plus uniform second moment); the conjugation norm difference is ≤2|t| ||L|| |Z−Z'|/(4μ^(3/2)). This proves the claim without assuming L has discrete eigenvalues. On every pair of probe spectral energies λ,λ′ the resulting double spectral multiplier is
    exp[−t² v (λ−λ′)²/(32 μ³)].
This is actual coherence loss when the other stars are ignored, not failure of joint unitarity. The true bounded one-star L has at least two distinct spectral points, since LΩ is nonzero and orthogonal to Ω. Pick two separated compact spectral intervals of nonzero spectral projection. An off-diagonal rank-one coherence between normalized vectors from these intervals has limiting Hilbert–Schmidt norm decreased strictly for t≠0 (uniform factor exp[−t²v dist(I,J)²/(32μ³)]). Thus the damping is an experimentally definable difference for this selected relational model, not merely a nonzero number multiplying an unattainable level pair.

All channel limits are in the *actual untruncated leading* history Hilbert space. For each finite q and compact time window the previously established regular all-angular depth-R/large-old-spin-j coherent-chart transfer, with smooth total positive cutoff for the true finite-j sandwich, gives the corresponding actual finite quantum preparations as close as desired for bounded probe measurements. One may choose R then j separately for each q, even for each window up to |t|√q. No simultaneous fixed-j rate in q, fixed macroscopic proper time, independent local-lapse scalar constraint or ordinary single-star positive-energy current follows. The stock Lean leaf checks the central second/third/fourth product-moment law for arbitrary q, the inverse-root cubic residual, the exact spectral phase rationalization and the noncommuting double-commutator identity. Concentration/CLT, operators, physical QSD inputs and finite-chart convergence are analytic.
