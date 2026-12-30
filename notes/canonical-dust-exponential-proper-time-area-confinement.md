[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exponentially long proper-time confinement of the true, unaveraged classical dust graph despite chaotic resonant shapes

Individual relative areas and holonomy shapes can exchange, separate and follow chaotic trajectories. That does *not* imply diffusion to macroscopically unequal faces. For a fixed finite homogeneous diagonal HLL gravity graph with Λ<0, the bare sum of the three physical directional areas changes by at most a fixed O(1), a directly calibrated angular correction to that sum changes by only O(j^(−1/2)), and all three individual occupations remain in an O(√j) band around the common leading area jp, for proper clock times as long as exp(c√j). At the triple-lock value the appropriate separated shear-energy barriers hold over that entire growing interval for the **actual unaveraged classical graph**, not only the limiting Hamiltonian. This exponential statement is not a quantum spectral theorem, nor persistence of an individual chaotic phase through that time.

## Exact original Hamiltonian in coordinates appropriate to the measurement

Work on the invariant diagonal homogeneous cubic graph sector already derived from the true [Han–Li–Liu generator](https://arxiv.org/abs/2005.00883), with both original clock choices: the vector constraint is identically zero on this sector and the scalar has a strict fixed sign since the negative cosmological volume term dominates. Fix β>0, L=|Λ|>0 and p>0, and set δ=j^(−1/2), A_i=j(p+δ I_i) the actual material face areas. The regular trigonometric connection terms include the nested Lorentz brackets, not only Euclidean plaquettes. In physical proper time, using canonical signs θ′=K_I, I′=−K_θ, the EXACT local Hamiltonian (up to its irrelevant constant) is
    K_δ=−3β{[h₀(p1+δI)−h₀(p1)]/δ² + e₀(p1+δI,θ)},
    h₀(P)=L √(P₁P₂P₃)/3 .
Here p1=(p,p,p). This follows by changing the time and area normalization in the exact original constraints, not by extrapolating the averaged pendulum. In the positive collar, square roots of each area have a common analytic branch and e₀ is a finite trigonometric polynomial in θ with coefficients analytic in the positive area ratios. Thus uniformly on any chosen bounded action domain and a fixed smaller complex neighborhood,
    K_δ=Ω* J/δ + K₀(I,θ)+O(δ),    Ω*=−βL√p/2, J=Σ I_i,
    K₀=(1/2)IᵀDΩ I−3β e₀(p1,θ).
J is the globally periodic common rotation action. One explicit canonical chart uses φ=θ₃ and the two angles θ₁−θ₃,θ₂−θ₃, with momenta J,I₁,I₂. A finite cover for angle centers causes no loss: the common phase is periodic there and the final symmetry-averaged invariants descend. There is no small-divisor condition on the slower shape motion, including its chaotic subset.

Writing I_⊥=I−(J/3)1, the common-angle mean is
    K̄₀ = βL/(4√p) (|I_⊥|²−J²/6) − (√p/β) U(θ_rel).
The U here is the full three-angle cosine polynomial already derived, since the true ē₀=(√p/(3β²))U. In particular K̄₀ is coercive in both real transverse area directions on any bounded J set, for *all* phases. Its quadratic form is indefinite before fixing J; silently assuming full coercivity would be wrong.

## The dressed material action and the exponentially accurate bound

Apply periodic analytic Hamiltonian averaging, e.g. [Neishtadt, 1984](https://doi.org/10.1016/0021-8928(84)90078-9), on the preceding fixed complex neighborhood. In fast time multiply the exact Hamiltonian by δ; its integrable part is a **constant** one-frequency rotation Ω*J and the analytic perturbation is O(δ). Thus there is a real canonical map distance O(δ) from identity on a smaller tube, such that in proper-time units
    K_δ=Ω* J*/δ + K̄₀(I*,θ*_rel)+O(δ)_independent_of_φ* + R_δ,
    ||X_{R_δ}|| ≤ C exp(−a/δ).
Any polynomial prefactor from division by δ is absorbed by decreasing a. One elementary reason no Diophantine or shape integrability input is needed is that the zero-mean primitive of the fast common rotation is integration over one period divided by Ω*. Performing one initial averaging on a fixed shrink gives the stated K̄₀ and O(δ) expansion. The analytic exponentially-many-orders estimate uses Hamiltonian vector fields with their single Cauchy loss per Lie bracket, not a repeated coarse two-derivative bound on scalar Hamiltonians. The standard one-fast-phase theorem controls the remaining oscillatory derivative directly.

More precisely the invariant in the *original* coordinates is, uniformly on every such bounded action tube,
    J*=J−(3βδ/Ω*)[e₀(p1,θ)−ē₀(p1,θ_rel)]+O(δ²).
The sign can be checked independently: the true bare J derivative at order one is +3βΣ∂_{θ_i}e₀ and the fast derivative of the correction is its negative. The arbitrary mean of this first primitive is fixed to zero. An initial normal-form step on a fixed strip gives the C¹ O(δ²) error in the action itself; the subsequent exponentially accurate elimination changes that first-order action only at order δ².

Take all initial I in any fixed compact set, all initial phases. Choose a bound J_b strictly larger than their initial |J| and choose a large transverse bound R *before* choosing δ: on |I*_⊥|=R, |J*|≤J_b the infimum of K̄₀ exceeds the supremum over the compact initial set by a fixed positive margin since U is bounded. Now construct the analytic transformation on a slightly larger tube. As long as the exact orbit stays there, for 0≤τ≤exp(c/δ), 0<c<a, the proper-time drift satisfies
    |J*(τ)−J*(0)|≤C exp(−(a−c)/δ).
Energy K_δ is exactly conserved, so after subtracting Ω*J*/δ the normal form implies
    |K̄₀(I*(τ),θ*(τ))−K̄₀(I*(0),θ*(0))|≤Cδ .
This remains true for the raw slow variables by near-identity of the transformation on the chosen fixed compact domain. Both possible first exits, |J*|=J_b or |I*_⊥|=R, contradict these bounds for all sufficiently small δ; the usual smaller/larger collar bootstrap proves existence and confinement through the entire interval. In particular P=p1+δI stays positive and the dominant volume sign and strict Brown clock domain really are maintained, rather than assumed at exponentially late times. Constants depend on the graph, β,L,p and launch compact set.

In directly readable units the first dressed meter is
    A_dress = Σ_i A_i − (3β/Ω*)[e₀(p1,θ)−ē₀(p1,θ_rel)].
Using J/δ=Σ_i A_i−3jp shows that its drift is O(δ): the true adiabatic drift divided by δ is exponentially small and the discarded first-order correction in this physical observable is only O(δ). The bare sum itself therefore varies O(1), not O(√j), even while individual areas exchange O(√j). On the entire exponential proper-time interval each |A_i−jp|≤C√j. The leading e₀ term here is the known signed curvature of the original graph evaluated at the calibrated common leading flux and measured twists; it is not the total Hamiltonian disguised as an independent conservation law. Energy by itself bounds J only as long as one *already* knows that the two transverse area actions do not escape.

## A long-clock exclusion experiment and its limits

At β²=3/13 define the directly computable slow shear energy from physical area differences and relative twists,
    E_raw = β²L²/(8p)|I_⊥|² + (L/2)(U_max−U).
It equals βL/(2√p)[K̄₀+βL J²/(24√p)] + L U_max/2, so it drifts O(δ) on the same exponential horizon. Take a preparation with r=|Σ exp(iθ_i)|≤1 and E_raw(0)≤3L/26−ε for fixed positive ε. At r=√5 the *exact* three-angle geometry implies U_max−U≥3/13. Since the kinetic contribution is nonnegative the actual physical trajectory cannot cross that radius before exp(c√j): an aligned Q=r²/9≈1 passage remains forbidden even though the true Hamiltonian continuously depends on the fast angle. Similarly at the sharp inner radial saddle the smaller barrier prevents C→M for initial C data with a fixed margin below that lower threshold. No arbitrary initial r already outside the tested barrier is excluded. Exactly at, or within O(j^(−1/2)) of, the proposed threshold this argument gives no exclusion.

This does not grant exponentially long *trajectory shadowing*, individual phase recurrence, fixed-spin quantum stability or full inhomogeneous graph confinement. It gives exponentially long actual classical adiabatic geometry bounds on the invariant homogeneous sector. For quantum geometry the separate earlier result supplies only a small c log j resolved record and does not resolve the O(1) bare summed-area drift inside the packet's own preparation width.

**Formal boundary.** CubicDustAdiabaticArea checks the precise fixed-common-action positive quadratic decomposition, global fast canonical-angle pairing, sign cancellation and positive kinetic barrier algebra. The analytic averaging, bootstrap and exponentially-long true-graph statements are mathematics outside the finite Lean kernel.
