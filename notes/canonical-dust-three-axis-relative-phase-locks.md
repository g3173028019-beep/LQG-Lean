[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Three equal-area axes in the actual HLL dust clock: a sharp Barbero-dependent switch between aligned and 120-degree extrinsic holonomy locks

Equal physical face areas do not force the three connection phases to coincide. On the large-spin regular volume flow all three frequencies now coincide, so the graph keeps a whole TWO-dimensional slow shape potential instead of the single triaxial pendulum. Its global maxima can be classified exactly. The aligned state is preferred below β²=3/13; a three-phase state with consecutive offset 2π/3 is preferred above it. At β²=3/13 three inequivalent types tie, and both of the main competing types are strictly locally stable. The aligned state does not lose linear stability until β²=9/7. This is a level crossing of the averaged gravitational shape potential and a change of classical locked trajectories, NOT a finite-graph thermodynamic phase transition or the ground spectrum of the full quantum theory.

Assumptions: fixed finite marked periodic cubic graph, physical ħ₀, Λ<0, uniform normalized opposed fluxes of length p>0 in three independent orthogonal axes, and true [HLL positive Gaussian/Brown Hamiltonians](https://arxiv.org/html/2005.00883v3#S2.SS2). Real initial link angles θ_i are axis aligned but unrestricted. Gauss is exact, D=0, and the negative Λ volume term keeps the true scalar negative with nonzero timelike margin at large physical j. A common shift θ_i→θ_i+Ω t√j is the leading volume motion, Ω=−β|Λ|√p/2. Neither the bare directions nor the relative phases need be inferred from a choice of real logarithm on SU(2).

## The whole resonant signed potential, before drawing any stability conclusions

Set B=β², A=1+B, S₁=Σ_{i<j}cos(θ_i−θ_j), S₂=Σ_{i<j}cos(2θ_i−2θ_j), and S₃=Σ_i cos(2θ_i−θ_j−θ_k) with the other two indices once. Projecting the complete three-pair zero-Λ scalar from the previous packets on the common fast-angle average gives
    e_avg=(√p/(3B)) U,
    U=[(1−7B)/16] S₁ + [(1+B)/32](S₂+S₃).
There is no independent constant. The complete Laurent convolution is small enough to replay exactly: use the signed unit basis for 2i sin, the unsigned basis for 2 cos, multiply the three original Lorentz products, retain wavevectors with sum zero, and combine conjugate modes. Each of the three difference modes has contributions −B/2+A/16; each doubled difference and each mixed (2,−1,−1) mode has A/32, with no further resonant frequencies. The supplied independent standard-library replay evaluates ALL nine coefficients and checks the missing constant. As a normalization check, when all angles agree the average is √p(1−3B)/(8B), the one-angle result. Discarding the mixed Lorentzian modes would alter the extrema and the threshold.

On the plane of traceless angles q_i=θ_i−Σθ/3 and collective scaled actions I_i=(A_i^(phys)−jp)/√j, the common rotation decouples. The proper-time shape system has
    q′=(β|Λ|/(2√p)) I_traceless,        I′=3β ∇_q e_avg,
    q″=(|Λ|/2) ∇_q U .
The sign is PLUS gradient: maxima of U are stable minima of the effective shape potential −U. This follows directly from the physical Poisson bracket and the positive transverse Hessian DΩ on the traceless plane, not from mistaking a signed constraint minimum for stability.

## A global proof, including configurations away from the symmetry walls

Put z_i=exp(iθ_i), Z=z₁+z₂+z₃, P=z₁z₂z₃. Then
    64 U = A[|Z|⁴−2 Re(Z³/P)]−16B |Z|²+45B−3 .
Indeed Σ_{i<j}z_i z_j=P conjugate(Z); hence Σ z_i²=Z²−2P conjugate(Z) and Σ z_i³/P=Z³/P−3|Z|²+3. These two identities recover S₂ and S₃ without losing the cubic phase dependence. Remove the common phase so P=1, up to the irrelevant threefold choice. Away from coincident z_i, Re Z and Im Z give regular local shape coordinates: the two tangent derivatives are proportional to i(z₁−z₃) and i(z₂−z₃), independent as real vectors for three distinct unit-circle points (three distinct points on that circle cannot be collinear). This avoids assuming a plotting region in the complex Z plane is the entire physical domain.

For Z=r exp(iχ), a nonzero interior critical point must have sin(3χ)=0 and
    2A r²−3A r cos(3χ)−16B=0.
Its positive radial root has 4r−3cos(3χ)>0; the second radial derivative of 64 U at it is 2A r[4r−3cos(3χ)]>0. No such point is a maximum. The interior candidate Z=0 has the three angles spaced by 120 degrees (and conversely); it is a strict local maximum for EVERY B>0. On a remaining wall two z_i agree, set c=cos(θ₃−θ₁). Then exactly
    16 U=−8B+(3−13B)c+3(1+B)c² .
This is strictly convex for −1≤c≤1, so only the endpoints may maximize there. Compactness now leaves exactly three candidate TYPES, modulo permutations and common angle:
    aligned: (0,0,0),              U=3(1−3B)/8;
    two against one: (0,0,π),       U=B/2;
    equally spaced: (0,2π/3,4π/3), U=(45B−3)/64 .
Aligned minus equally spaced is 9(3−13B)/64, and two-against-one minus equally spaced is (3−13B)/64. Thus (i) B<3/13: aligned alone maximizes; (ii) B>3/13: the equally spaced type alone maximizes; (iii) B=3/13: all three types, and no continuous set between them, maximize. This is an ordering across a family of theory parameters, not a physical observer varying β in time. Chirality/permutation labels require marked axes; the order of the three indistinguishable phases is not counted as a new unmarked vacuum.

## Proper-time local shape spectra: coexistence differs from loss of stability

At aligned θ write small traceless displacements q_i. Since Σ_{i<j}(q_i−q_j)²=3 Σ q_i²,
    U=U_align + [3(7B−9)/64] Σ q_i² + O(|q|⁴).
Both independent proper-time shape frequencies have squared value 3|Λ|(9−7B)/64 for B<9/7; above this value both directions grow linearly with exponent squared 3|Λ|(7B−9)/64. At equality the zero linear frequency is NOT evidence of a stable oscillator: on the exact two-equal wall U−U_align=3(1+B)(1−c)²/16>0. This wall is invariant by interchange symmetry, and its quartic inverted displacement gives nonlinear instability of the aligned equilibrium. In particular the global switch at 3/13 occurs while aligned remains a local stable lock, not at its linear spinodal.

At the 120-degree state, |δZ|²=(3/2)Σ q_i² and U−U_120=−(3B/8)Σ q_i²+O(|q|³). Its two squared proper-time frequencies are 3B|Λ|/8. At (0,0,π) the two irreducible directions split: for (1,−1,0) the linear acceleration eigenvalue is |Λ|(11B−5)/64, while for (1,1,−2) it is −3|Λ|(3+19B)/64. This follows by substituting the first split into the full cosine sums and the second into the boundary polynomial; negative acceleration eigenvalues are oscillatory, positive ones are unstable. Thus the intermediate two-against-one competitor is strictly locally stable at the triple crossing too. No claim about every stationary saddle in the shape torus is necessary for the global maximizing classification.

## Genuine graph readout

Use the oriented flux triad at the two ends of a link to measure its adjoint twist D_i=e^(iθ_i), a pair of bounded, smoothly capped transported-frame matrix elements on this nondegenerate collar. On a homogeneous launch these are the standard rotations about the three perpendicular axes; the chosen phase convention is shared with the true signed scalar. The bounded symmetric Q=|D₁+D₂+D₃|²/9 has limiting values 1, 1/9 and 0 on the three candidate types. Products D_i conjugate(D_j) remove the rapidly moving common angle, so the discrimination and the small oscillation of relative phases do not depend on tracking a branch of atan2 or measuring an open fundamental holonomy. The leading per-direction areas are initially the same jp on all these preparations.

Both the exact finite-time classical averaging and the fixed-ħ₀ proper-time quantum transport argument in canonical-dust-fixed-planck-fixed-lambda-proper-area-lock.md apply: the equal-area torus has the same strict transverse shape maximum; resonant averaging now retains EVERY full-graph twist weight of sum zero. On homogeneous data translations enforce equality of the edge derivatives in each direction. Restricting the full averaged force therefore gives exactly the two-angle expression above, not an assumption that inhomogeneous quantum modes were discarded. Physically squeezed Gauss packets realize these relative-phase/area readouts on every fixed proper interval. The local frequency and stability labels above concern the two homogeneous relative phases, not an unstated stability proof against every spatial wave or a fixed-spin quantum optimality theorem. Full graph eigenstates, tunneling among the three shape basins and a quantum thermodynamic phase transition remain separate questions.

**Verification boundary.** The exact Laurent replay checks the entire projected original Hamiltonian, and stock Lean checks its invariant reduction and boundary values, critical radial Hessian, cubic crossing and aligned quartic wall identity. Classical extremum classification, proper-time linear spectra and true-quantum preparation/readout are analytical.