[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Single finite-area ring: three true-time regimes for physical volume births

Continue with the same cylindrical z-Wilson ring, finite microscopic ℏ, all transverse spins initially trivial, and the full signed massless-scalar-plus-gravity source. Use one positive-rate projector P_w every D=32 longitudinal sites: either the physical positive AL-volume star, or one of the resolved local nondegenerate templates with positive rate from [the single-loop limit](hll-actual-single-ring-finite-clock-volume.md). Marked patches have disjoint endpoint support and one H_v cannot touch two. Write γ=||P_w H Ψ_N||², independent of large N: γ≥4m² for the positive-volume star and γ=4m² for the fully resolved bright template. We do not assume higher-order darkness of other templates at other time scales.

At proper times τ_N=t N^(−α), α>0 and fixed t≠0, the expected count in arc R satisfies
```
E K_R ∼ |R| N γ τ_N²/(Dℏ²)
```
for nonzero arc length, in normalized unit-circle coordinates. At α>1/2 the probability of any event tends to zero. At α=1/2 the [positive Poisson point limit](hll-actual-single-ring-finite-clock-volume.md) holds. At every 0<α<1/2, the number of measured positive-volume sites grows, admits a law of large numbers, and its spatial fluctuations centered at the **actual means** converge at finite-dimensional level to Gaussian white noise:
```
(K_f−E K_f)/√(N τ_N²)  ⇒  Normal(0, γ/(Dℏ²) ∫_(S¹) f(x)² dx).
```
Here K_f is the weighted count with bounded real continuous f, or a finite sum of arc indicators with boundary length zero. Disjoint arcs have asymptotically independent centered fluctuations. This is an equal-time physical point-count statement; no independent time increments or α=0 fixed-time theorem follows.

## Uniform finite-order argument, not a Poisson ansatz at growing intensity

1. For any desired fixed raw-moment or cumulant order r and fixed α>0, use [the bounded-source comparison on the full physical state](hll-actual-single-ring-finite-clock-volume.md) with a fixed but sufficiently high local spin/occupation cap. Its vector error is ≤C_k N³|τ_N|^(k+1). Choose k depending on r,α so this beats N^(−2r−2). Since counts are bounded by O(N), all moment or cumulant comparisons through order r now have o(1) error. This can be done separately at each finite r; the statement always concerns the same *untruncated* original state. The chosen comparison H_c is a uniformly bounded finite-range local sum. Only the individual local terms are uniformly bounded, not its total norm.

2. Let d distinct marked projections be specified. A product of fewer than d local H_c letters misses at least one marked support, whose P_w annihilates the initial state. Hence the joint projection annihilates H_c^j Ψ_N for j<d. The bounded source Heisenberg Taylor formula on the joint spectral projection through order 2d has coefficients and remainder controlled uniformly in all locations and N: finite nested supports can enlarge only the union of d fixed neighborhoods by finitely many sites. All terms below 2d vanish by splitting at the projection. Thus the probability of all d sites being occupied is O_r(|τ_N|^(2d)). For one site the leading coefficient is exactly γ/ℏ² and
```
p_w=(γ/ℏ²)τ_N²+O(|τ_N|³),
```
uniformly; this uses one actual source action on the initially low spin/Hermite vector. The finite-cap comparison can be chosen to make the full-unitary error smaller than any of these fixed powers. Higher local probabilities are **not** assumed independent.

3. Control the connected contributions. Taylor-approximate each local Heisenberg P_w(τ_N) for H_c in operator norm to a fixed degree L by its nested-commutator polynomial. The remainder is O_L(|τ_N|^(L+1)) uniformly, and the approximation has genuinely fixed support radius ≤10+8L. Choose L so N^r|τ_N|^(L+1)=o(1). For a tuple of r markers whose enlarged supports form a disconnected union, the endpoint-product spin network and scalar state factorize all ordered subset moments of the approximate tuple between components; its connected coefficient is zero. This remains valid even though overlapping local polynomial approximants need not commute. Each tuple's error in its finite partition formula is O_r(|τ_N|^(L+1)), with total o(1). There are only O_(r,L)(N) connected tuples along the material ring. In a connected tuple with d distinct sites, the product of subset moments in any partition is O_r(|τ_N|^(2d)): the sum of distinct-occupancy counts of those subsets is at least d. This uses commuting *true evolved projections* for reducing repeated powers within a subset, and the genuine finite-order bounds from step 2. Thus connected tuples with d≥2 together cost only O_r(Nτ_N⁴). The d=1 tuples have the exact Bernoulli cumulant p_w+O_r(p_w²).

For scalar weights f this proves at every fixed r≥1
```
κ_r(K_f) = ∑_(w) f(w/N)^r p_w + O_(r,f)(Nτ_N⁴) + o(1).
```
The law of large numbers and Gaussian limit at 0<α<1/2 follow: the variance is asymptotic to the stated leading integral, all higher centered normalized cumulants vanish, and the Gaussian moment problem is determinate. Apply to linear combinations for joint convergence. The same proof at α=1/2 produces all compound-Poisson spatial moments consistently with the exact finite-time characteristic; at faster times the first moment suffices. Centering merely by the leading term instead of the actual mean can introduce a non-negligible bias in some slow-shrinking regimes, so the latter is used for the fluctuation theorem.

This crossover therefore gives a family of nontrivial, source-normalized, gauge-invariant observable limits on one finite-area graph-refinement family, including times parametrically *longer* than the original first-rare-event scale. The marks count specified geometry-changing patches, not all gravitational four-volume, and the theorem does not make this singular Wilson-line state a smooth GR vacuum.

**Formal scope.** The core certificate verifies the multi-mark Taylor split, order choices for arbitrary moment order, and the power counting that separates the three regimes. Finite-range expectation factorization and the limiting probability arguments are analytic.
