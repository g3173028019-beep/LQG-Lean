[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual positive AL interior-volume histories on arbitrary finite original clock intervals

The preserved old-face metric calibration is not the dynamical Ashtekar–Lewandowski volume. We now obtain normalizable actual energy-selected states whose TRUE interior volume has a nonzero probability of a prescribed nondegenerate macroscopic-scale interval at every time of an arbitrarily chosen fixed original clock interval. The proof does not presume commutation of energy and volume. It gives an explicit positive preparation and success lower bound, and an extensive genuinely measurable volume in the fixed-color multi-star physical realization. It is weaker than high-probability single-cell metric concentration at long macroscopic times, which remains open.

## 1. A real positive-volume initial spectral packet

Use the actual original spin-two ALM nonrotational dust self-adjoint generator on its exact common QSD/Master point sector, or separately the actual positive-root massless scalar generator. Write A=H/hbar for its UNSCALED actual frequency. For the scalar model take a compact band of strictly positive pre-root frequency as in alm-massless-scalar-positive-square-root-clock-and-all-contact-response.md; on the selected sign sector the original scalar momentum is exactly hbar A. The dust model may likewise choose a positive band from the nonconstant limiting signed law where that law has positive part. No relation between the two finite-color spectral measures is assumed.

Choose a genuine nondegenerate coherent bare old-star state at sufficiently large finite k, with normalized true AL volume concentrating at v>0 on fixed finite graph words. Let P be the actual bounded spectral projection of V_AL/k^(3/2) onto a fixed closed interval [v_-,v_+] with 0<v_-<v<v_+. This uses the full grouped volume on the current actual loop graph, not the conserved ordinary area calibration. Its restriction as an effect to the positive scalar spectral subspace is meaningful even if volume itself does not preserve that sign subspace; the state will always be in the strict positive source sector.

Take a broad compact actual frequency band B of width W>0 corresponding to a fixed positive-mass interval in the scaled energy limit, with endpoints of limiting measure zero. Its actual spectral projection of the bare state has norm squared tending to the positive limiting band probability. This band-selected vector still has true normalized volume concentration at v in the high-spin limit: approximate its limiting band indicator in the spectral L2 norm by bounded continuous functions, then finite sums of genuine short-scaled-clock pulses. Weak spectral convergence controls the finite-k approximation errors; the fixed-word Duhamel and volume concentration proof controls every fixed such finite pulse combination; P has norm one, so the errors pass without any unbounded volume estimate. Finally remove the finite pulse approximation. This explicitly establishes the broad-band input before making the band increasingly narrow in physical energy units.

At a fixed sufficiently high k let psi be that normalized actual broad-band preparation, and choose c>0 such that ||P psi||²>=c (e.g. c=1/2 after the preceding high-spin construction). All arguments below are at this actual k, using its original unscaled source A. No claim that further narrow-shell postselection preserves tight concentration is made.

## 2. A narrow actual energy shell with positive preparation mass AND volume probability

Fix any eta with 0<eta<=W. Partition B into M=ceil(W/eta) disjoint Borel intervals of width at most eta (assign shared endpoints to a single interval). Let E_j be their actual spectral projections of A. Put

    q_j=||E_j psi||²,     psi_j=E_j psi/sqrt(q_j) if q_j>0,
    p_j=||P psi_j||²,    p_j=0 if q_j=0.

Then sum q_j=1, 0<=p_j<=1. Since sum E_j psi=psi, Hilbert-space Cauchy-Schwarz gives, WITHOUT assuming P and E_j commute,

    c <= ||sum_j P E_j psi||² <= M sum_j q_j p_j.

There exists a band j with simultaneous guarantees

    q_j >= c/(4 M²),          p_j >= c/(4 M).                     (1)

Proof: if every j missed one of these, set q0=c/(4M²), p0=c/(4M). Every product q_j p_j is at most q0+q_j p0. Indeed in the low-selection case it is at most q0 since p_j<=1; otherwise its geometric probability is less than p0. Summing gives sum q_j p_j<=M q0+p0=c/(2M), contradicting the previous lower bound c/M. This finite selection argument avoids an assumption that typical infinitely sharp energy states have semiclassical volume.

Choose this actual normal narrow-band vector phi=psi_j. Its old colors, exact original weak/Master point conditions and positive physical norm are unchanged. If using scalar time, its original strictly positive spectral momentum condition remains exact. The *conditional* narrow-band success probability is bounded by (1), and the overall success probability includes the earlier genuine positive broad-band mass. No repeated preparation cost is hidden in a statement that such a state already exists for free.

## 3. True AL volume throughout finite nonzero original time

Let e_j be a center of the chosen interval. Spectral calculus for the actual self-adjoint A gives

    ||exp(-it A)phi - exp(-it e_j)phi|| <= |t| eta.

This holds at every original clock t, because the frequency support has width at most eta. Since P is a bounded projection on the ambient sector, triangle inequality gives

    ||P exp(-it A)phi|| >= sqrt(p_j)-|t| eta.

For an arbitrary finite T>0 choose eta sufficiently small that eta<=W and

    eta <= c/(32 W T²).

The bound M<=2W/eta implies eta T <= (1/2) sqrt(c/(4M)). Therefore at EVERY |t|<=T we have

    Pr_t[v_- k^(3/2) <= V_AL <= v_+ k^(3/2)] >= c/(16M) >0.        (2)

No exchange of k and macroscopic time limits has occurred. The selected state depends on T and k and may be rare; the generator is the genuine full source, never a truncated contact-word Hamiltonian or selected classical trajectory. Its volume effect at actual time t is the corresponding genuine relational Heisenberg effect exp(it A)P exp(-it A).

For fixed T and growing k the normalized broad-band width is fixed while W grows proportionally to sqrt(k) for dust or k for scalar. Taking eta=c/(64WT²) at sufficiently large W gives upper bound M=O(W²) with constants for the chosen band and T. Thus the guarantees scale at worst p(volume at t) >= const/W² and q(narrow selection) >= const/W⁴. The probability lower bounds can shrink as k grows. They are not a proof that volume stays close to v with probability approaching one for the same original time window. The construction differs from the prior time-averaged dispersion theorem: there the input was a broad coherent packet and the conclusion forbids a bounded-rank history approximation; here a rare, narrowing true-energy-selected packet is deliberately prepared.

If a nontrivial coherent phase contrast is desired, choose two disjoint positive broad bands of positive limiting probability and perform the above selection independently on each. On a fixed physical two-star product choose in addition two orthogonal true spectral labels of the other original star, in ascending frequency order. It suffices that both auxiliary labels lie in narrow disjoint bands, whose existence follows from its own nonconstant limiting law. Superpose the two tensor packets with nonzero coefficients. The actual full unitary produces the distinct phase-center sums, with errors bounded by the two narrow widths on the same finite clock interval. Tracing over the labeling star gives the exact incoherent sum of the two local probabilities because its two orthogonal spectral sectors remain orthogonal under the true evolution. Thus the selected star retains the positive volume lower bound for all |t|<=T in a genuine global coherent phase code, not only in a single nearly stationary shell. This is an actual relational-clock preparation, not a claim of causal interaction between these two stars.

## 4. Extensive actual volume in the original physical graph sector

Use N genuine repeated congruent local stars with matching old ordinary colors on a large rigid closed graph, as in the previous fixed-color positive product realization. Put the selected normalized state at every such star. At a finite clock time the total original generator is the sum of the actual local self-adjoint sources on their commuting factors, so the evolved state remains a local product on this realization. Its true vertex-volume observations commute across distinct vertices (opposite ends of genuine ordinary links commute under left/right actions). This conclusion uses the existing factorized sector construction, not a proposed general local factorization of interacting quantum gravity.

For each selected site observe the event P, i.e. actual V_AL in the nondegenerate interval. At each fixed t the independent Bernoulli count S of successes has mean m(t)>=N p_min with p_min=c/(16M) and variance <=m(t). Even with covariantly equivalent but non-identical local preparations the same estimates hold if all lower probabilities are at least p_min. Chebyshev and N p_min<=m(t) give

    Pr_t[S<N p_min/2] <= 4/(N p_min).

Since ordinary AL total volume over these sites is their sum of positive commuting local volume observables, this yields

    Pr_t[V_total >= v_- k^(3/2) N p_min/2] >= 1-4/(N p_min)

uniformly at every fixed |t|<=T. Only spectral events of the unbounded volume are used; no moment or domain of an unbounded operator on an extremely energy-narrow vector is assumed. One may choose N sufficiently large compared with W² to make the actual volume at least this explicit extensive threshold with arbitrarily high probability throughout the finite window (uniform marginals, not a joint stochastic history claim). For a fully residual symmetric graph use congruent covariant local preparations whose product and total-volume event are invariant; alternatively retain the already authenticated rigid old graph orbit.

This is a macroscopic positive actual AL interior-volume existence theorem at any finite original clock horizon on the named physical sectors. Its calibrated old areas remain the original conserved ones at all times. The per-cell lower fraction p_min may be small and can decrease with k; it does not establish a correct classical volume density, spatial metric dynamics, or Einstein recovery. The refined physical continuum and uniform-in-k unfiltered long-time interior geometry remain major gaps.

**Verification.** ALMPhysicalVolumeSpectralWindow.lean kernel-checks the finite low-selection/low-geometry dichotomy, weighted sum contradiction giving simultaneous preparation and volume lower bounds, persistence of positive projected probability under bounded norm error, and the finite independent-count normalization for the uniform volume bound. Original source sign, spectral localization, Hilbert-Schmidt/Cauchy-Schwarz estimates, true-volume identification and product physical geometry are analytic as specified.
