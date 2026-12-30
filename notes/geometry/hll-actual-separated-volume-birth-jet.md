[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive weak refinement limit of the original separated volume-birth amplitudes

The unsmeared AL generator fails to converge strongly on the fixed Wilson ring [for a concrete reason](hll-actual-refinement-volume-birth.md). Nevertheless a definite part of its *actual dynamics* has a positive continuum limit, in an ordered and measurable sense: for every fixed number k of well-separated new positive-volume corners, the first nonzero Taylor coefficient exists, including its complex amplitude. With scalar normalization N^(−1/2) of the original source, these coefficients form the symmetric tensor powers of one physical creation profile on the material loop. This does not construct the full limiting unitary, exchange time and graph limits, or propose a substitute microscopic interaction.

Assume the hypotheses of the preceding calculation: [Han–Liu (2.55)–(2.68)](https://arxiv.org/pdf/2101.07659v1), fixed ℏ>0, a periodic N³ cubic graph, and the same unchanged closed fundamental z-Wilson ring on successively finer graphs. Attach a unit scalar vector in the common algebraic test domain of all finite source powers, for instance the product Gaussian. The effect is sourced by the signed full gravity-plus-scalar Hamiltonian H_N, not by replacing it with a sum of fitted oscillators.

## Exact earliest order at k separated marked sites

Write H=Σ_v H_v on the algebraic domain. There is a **uniform finite range on this core**, including the global K in (2.58): a Euclidean term E_u uses edges with endpoints in the unit ℓ∞ box about u. In [ΣE_u,ΣV_w], only w within distance 1 of u contribute; the resulting [E_u,V_w] uses edges in the radius-2 box around u. In the open matrix commutator with a link at v only u within distance 2 of v can survive. Thus each original Lorentzian term H_v (and its reverse ordering) and its scalar terms use only degrees of freedom with endpoints within distance 4 of v. No finite propagation speed is asserted for the full exponentiated unbounded operator from this fact.

Let I consist of k longitudinal ring vertices having cyclic separation at least d=17. Prescribe one of the four transverse xy plaquettes q at each, and let P_I project on the *entire* center-parity event in which exactly those k boundaries have toggled relative to the initial Wilson ring. These are joint functions of the real edge areas. The total absolute volume is NOT the sole event: other center channels are not discarded when discussing the full dynamics, only when specifying this measurement.

For j<k, P_I H^j s=0: a local letter H_v cannot touch two such longitudinal slabs. At order k every factor must touch exactly one, leaving no extra remote insertion. Moreover any factor touching a target sits within four longitudinal steps of it, hence its full support lies within eight steps of that target. The full supports for different targets are therefore disjoint. This stronger separation excludes cancellation of unobserved extra flips between different letters. In each support, the actual parity change must be exactly its one prescribed elementary boundary. The Lorentzian double-plaquette words and scalar words cannot do it. Of the single-plaquette Euclidean terms, exactly the pierced, nonzero-volume corner survives, by the one-square angular computation.

In the normalized spin-network basis, each disjoint local factor therefore makes the same unique local intertwiner replacement as on the isolated ring; the other occupied sites have not been changed there. Distinct operators on these disjoint edge sets commute, and the SU(2) orthonormal spin-network contraction factorizes over the disjoint changed intertwiners, even though the z-ring is closed. Define t_I with all these simultaneous local replacements in the same tensor phase convention. Then
```
P_I H^k(s⊗η) = k! (∏_(v,q)∈I h_q) t_I⊗η,
P_I U_N(t)(s⊗η) = (−it/ℏ)^k (∏h_q) t_I⊗η + o(t^k)
```
in norm at **fixed N,k**. Translation along the material ring fixes the phases; h_q may depend on quadrant, but |h_q|=m from the genuine five-half-spin source matrix, independent of N. All k! orders give the same complex product, not merely the same modulus. The differentiability statement needs only the actual common domain of H^k. Each limiting target has exactly k vertices of positive full AL volume v_q=48^(1/4)(|β|κℏ/8)^(3/2), all others zero, and the scalar preparation stays untouched in this leading channel.

## Refinement: probabilities and phase-sensitive probes

For N≥kd there are
```
C(N,k,d)=(N/k) binom(N−kd+k−1,k−1)
```
unordered permissible longitudinal sets, k≥1. Choose a marked starting vertex (N choices), count its ordered positive cyclic gaps each ≥d by summing the k gap excesses to N−kd, and divide by k choices of mark. There are four independent quadrant labels at each of the k selected sites. The fixed-d, fixed-k asymptotic is C=N^k/k!+O(N^(k−1)). Different sets have disjoint terminal parity events. If Π_(k,N,d) is their union, and U_N^Z(t)=exp(−it H_N/(ℏ√N)), it follows that
```
lim_(N→∞) lim_(t→0) t^(−2k) Prob(Π_(k,N,d);U_N^Z(t)s)
        = (4m²/ℏ²)^k/k! .
```
Conditionally in these ordered limits, longitudinal positions have the law of k unordered independent uniform points of the material unit circle; quadrant marks are independent and uniform. The exclusion of finitely many lattice neighbors removes only O(1/N) of ordered tuples at fixed k, so the result is not sensitive to using d>17. These are *earliest-order* factorial coefficients, not the full finite-time probabilities of a Poisson process.

There is a stronger coherent limit using interfering final targets. Let X=S¹×{four quadrants} with Lebesgue measure of total one on S¹ and counting measure on the quadrant. For a continuous symmetric profile F on X^k, construct the actual normalized-scale target test vector
```
F_N=√(k!) N^(−k/2) ∑_I F(x_I) t_I⊗η ,
```
where x_I are the material coordinates n/N and quadrants, and each unordered allowed I appears once. Its norm squared tends to ∫|F|². Orthogonality and the exact product above give
```
lim_N ⟨F_N,(H_N/√N)^k(s⊗η)/k!⟩
       = (1/√(k!)) ∫_(X^k) conjugate(F(x)) ∏_a h_(q_a) dx .
```
This is the k-particle component of an exponential vector with definite one-particle profile ξ(x,q)=h_q. The single profile fixes the *relative phases* across all separated multiparticle probes. Only the projected Taylor coefficients are identified with these tensors; neither Fock dynamics of the entire LQG source nor a normal limit vector in the original AL Hilbert space is inferred.

For pure scalar renormalization Z_N, a nonzero finite one-corner macroscopic intensity requires N|Z_N|² tending to a nonzero finite limit. The separate strong-generator obstruction on the same cylindrical vector instead requires |Z_N|√N→0 unless there is a genuinely new fine-geometric counterterm. Thus a purely scalar normalization that makes those raw AL generator images strongly Cauchy would erase **every fixed-k leading separated volume-birth coefficient**. The weak material readout above and the naive AL strong limit are genuinely different alternatives, with an explicit source-derived distinction.

**Formal scope.** The associated lean core target checks the arbitrary separated-slab incidence range, the indistinguishability of ordering of commuting local amplitudes, the combinatorial word factorial, and the finite collar count behind dilution. The original-source contraction, Hilbert-space derivatives and the Riemann integral passage are analytic.
