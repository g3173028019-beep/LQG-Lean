[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True finite-clock scaling limit for counts of newly positive full AL volumes

**Result.** At fixed microscopic ℏ, for an explicit extended, gauge-invariant, initially zero-volume geometry on successively finer material tori, count the new **positive actual vertex volumes** at separated probe sites. Under the original signed gravity and massless scalar Hamiltonian, at proper time τ=t/N^(3/2), the spatial point measure converges at **every fixed real t** to a homogeneous Poisson random measure with positive and computably bounded intensity. This is a joint fluctuation-time limit of actual bounded quantum measurement probabilities, not a limit of Taylor coefficients and not a guessed Poisson dynamics. It is not unscaled fixed-proper-time Einstein propagation.

Use [Han–Liu, arXiv:2101.07659v1](https://arxiv.org/pdf/2101.07659v1), (2.55)–(2.68), on N³ sites, N a multiple of D=16, fixed nonzero β, positive κ, ℏ and the fixed scalar length unit; Λ and scalar potential vanish. Let M=N³. On **each** straight periodic z line put its normalized fundamental Wilson character; x and y link spins are all zero. Different lines use disjoint links. Tensor their product with independent centered equal-width real scalar Gaussian factors at all sites to form Ψ_N. This is a genuine Gauss state with a singlet between the two z half-edges at every vertex. Initially V_wΨ_N=0 at every site. Filling all lines is a specified graph-dependent preparation, not the same single cylindrical ring as in [the strong-generator obstruction](hll-actual-refinement-volume-birth.md).

## Exact one-source geometry and positive intensity

Let P_w=1_(V_w>0) be the spectral effect of the physical AL vertex volume. Monitor the sublattice S_N=D(Z/N)³, meaning the sites whose three coordinates are multiples of D. Their stars have disjoint edge sets; all P_w commute. No positivity threshold fitted to a state, scalar readout, or boundary detector is used.

On the algebraic domain H=Σ_v H_v including the adjoint half-sum. [The actual source-word locality proof](hll-actual-separated-volume-birth-jet.md) puts all edge endpoints/sites of H_v in the radius-4 material cube around v: locality of [h⁻¹,K] is preserved despite the globally written K. Thus H_vΨ_N can excite at most one monitored P_w when D=16. If H_v does not touch w's incident edges, it commutes with P_w and P_wH_vΨ_N=0. For large N the finite number
```
γ=||P_w ∑_(|v−w|∞≤5) H_v Ψ_N||²
```
is independent of w and N. Its evaluation uses only a finite neighborhood, spin-network contractions with ≤18 holonomy letters per source action and scalar Gaussian moments of order ≤4. In particular, if b is the explicit *per-vertex* first-action bound B/N³ [computed here](hll-actual-finite-spin-computable-time-window.md), then
```
4m² ≤ γ ≤ (11³ b)²,
m²=(3/32) r² |β|ℏ/κ,
r=(105·76^(1/4)/19−3·12^(1/4))/12 .
```
There is no assumption about unknown global variances in the strict lower bound.

To check the lower estimate on this new preparation: at a marked w choose any of its four horizontal xy squares. At w the real signed Euclidean term creates exactly the same triplet/triplet, total-singlet positive-volume matrix element h_q as in [the five-half-spin calculation](../phenomenology/han-liu-plaquette-pure-geometry.md). At the three other corners there are now pre-existing vertical singlet pairs; the horizontal Wilson insertion at ungrasped corners gives horizontal singlets tensor these vertical singlets. Each is a normalized spectator intertwiner for this matrix element, not removal of any Hamiltonian term. A grasp at a *different* corner would instead put the vertical triplet there and leave a singlet at w; it is orthogonal to this target. Distinct chosen squares have orthogonal edge parities. The scalar is neutral and two elementary plaquette boundaries in the Lorentzian word cannot coincide with one elementary boundary. The four target vectors are in ran P_w, each has |⟨target,HΨ_N⟩|=m, and all are mutually orthogonal. Other channels may add to γ. No assumption about their coefficients or about whether the ungrasped corners have positive volume is required.

## Why the actual source obeys a fluctuation central limit here

In the Peter–Weyl decomposition, the chosen spins on all links are definite, and the magnetic tensor is the product over vertices of their invariant tensors: there is one singlet linking the two vertical half-edge factors at each vertex. For an expectation of products of local words on sets having disjoint endpoint neighborhoods, each component must return its own affected edges to their original spins. On that spin block the edge magnetic space splits into the two endpoint factors, and the vertex intertwiners and scalar Gaussians are a product between disjoint neighborhoods. The expectation therefore **factorizes exactly**; a Wilson ring wrapping the torus does not introduce an undetected long-range correlation between these local words. On each finite word the spin cap grows by at most nine per Hamiltonian letter; scalar polynomial moments at each finite order are finite. All finite-order local expectations have bounds independent of graph size for boundedly many letters, since the number of graph terms per vertex and their coefficient bounds are fixed. For any fixed-radius pattern their values are exactly independent of N once there is no wrap-around ambiguity.

Let µ=⟨H_v⟩, X_N=(H−Mµ)/√M. Its variance s² is the limiting finite sum of covariances over overlapping radius-4 neighborhoods. Now assign a phase θ_w to each monitored site and set
```
W_N=∏_(w∈S_N) exp(i θ_w P_w),      Y_N=W_N X_N W_N† .
```
W_NΨ_N=Ψ_N. Each local volume phase preserves every edge-spin block and the common algebraic domain. Its star is disjoint from other monitored stars. Hence Y_N is again a scaled sum of local centered words supported in a uniform radius (at most six). This remains true for different phases in different macroscopic regions. Conjugation is used for the proof; the physical experiment has **no intermediate pulse**.

For any fixed ordered product of X_N,Y_N, expand its expectation into a sum of local centered words. Join two letters when their endpoint neighborhoods overlap. A tuple with an isolated letter has zero expectation by the exact factorization. A tuple with c connected components has O(M^c) placements for fixed word length, by choosing one anchor per component and finitely many relative positions. After scaling by M^(−k/2) only partitions of an even k into connected pairs survive; tuples where two pairs meet are lower order. Disjoint pairs commute and factorize. The contribution of each pairing is the product of its *ordered* two-point covariances. This proves the joint Wick rule on moments without replacing the underlying H_v by commuting random variables. The single-field spectral measures converge weakly to a centered Gaussian of variance s² (Gaussian moment determinacy and the uniform moment bounds). In particular the argument applies to any choices of self-adjoint extensions agreeing on the actual core.

Both marginal variances are s². The ordered cross covariance is particularly informative:
```
c_N = ⟨X_N Ψ_N,Y_N Ψ_N⟩ = ⟨X_N Ψ_N,W_N X_N Ψ_N⟩
    = s_N² + (γ/M) ∑_(w∈S_N)(exp(iθ_w)−1).
```
For the last equality, X_NΨ_N has at most one monitored volume occupied in every component, and P_wΨ_N=0. Its one-site occupied squared weights are γ/M. For large N the formula is exact; s_N²→s². Generally c is complex: setting it equal to its real part would lose the Poisson law.

## No exchange of an unbounded Taylor series with refinement

For completeness, turn the Wick moments into an actual finite-t characteristic function. For the centered Gaussian law define the monic Hermites by exp(ux−s²u²/2)=Σ H_j(x)u^j/j!. In the limiting ordered X-block followed by Y-block all pairings internal to either block cancel when using these Hermites. Precisely the cross pairings survive:
```
lim_N ⟨H_j(X_N)Ψ_N,H_k(Y_N)Ψ_N⟩ = δ_jk j! c^j .
```
This is a finite identity at each degree: distinguished internal pairs cancel by opposite signs, and a complete cross pairing exists iff j=k, in j! ways. For fixed t the Fourier function exp(−itx/ℏ) is approximated in the single Gaussian L² law by its Hermite expansion with coefficients exp(−s²t²/(2ℏ²))(−it/ℏ)^j/j!. The same finite polynomial approximates each marginal expression in limsup N norm: its squared error is a continuous function of at most polynomial growth, so weak convergence and a uniform higher moment imply convergence of this error to the Gaussian one. Cauchy–Schwarz then bounds the error in the mixed characteristic by those two marginal errors. Finally the cross series converges absolutely since |c|≤s². We obtain at finite t
```
lim_N ⟨exp(−itX_N/ℏ)Ψ_N, exp(−itY_N/ℏ)Ψ_N⟩
      = exp[(t²/ℏ²)(c−s²)] .
```
This avoids any assumption of uniform analytic-vector or moment-generating bounds for the original unbounded Hamiltonian.

## Positive actual volume counts

The left side is exactly the expectation of W_N in the freely evolved state exp(−itH/(ℏ√M))Ψ_N, since the common mean phase cancels. Embed the torus in unit material coordinates. For continuous θ_w=θ(w/N), or phases piecewise constant on continuity sets of volume, the preceding exact covariance converges by a Riemann sum, giving
```
lim_N ⟨W_N⟩_(τ=t/√M)
  = exp{ [γ t²/(D³ℏ²)] ∫_(T³) [exp(iθ(x))−1] dx } .
```
This is the characteristic functional of a homogeneous Poisson point measure at that t, with intensity γt²/(D³ℏ²)>0 for t≠0. Equivalently, any finitely many disjoint material regions of boundary volume zero have limiting **independent positive-volume site counts** with those means times their material volumes. In particular the limiting probability that at least one of the monitored vertices has positive physical volume is 1−exp[−γt²/(D³ℏ²)], with an explicit lower bound from the actual curved-corner matrix element. This is stronger than the infinitesimal one-ring result but involves a different, lattice-filling true spin-network preparation and a simultaneous N,t scaling. It does not establish independent increments at different times, propagation between the observed births, finite event densities at fixed unscaled τ, or a four-dimensional Einstein evolution. The points count positive-volume *markers* on the specified sparse sublattice, not every volume in the graph or particles of a putative continuum field.

**Formal scope.** The short core Lean certificate addresses sparse-star exclusivity, cancellation of internal Hermite pairings, the number of complete cross pairings, and finite single-marker phase bookkeeping. Local source normalization is in the earlier checked modules. The fixed-spin tensor factorization, unbounded-operator moment argument, Gaussian L² error approximation, and probability convergence are analytic.
