[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Can the actual heat measure carry a surface momentum? Even one resolved puncture forbids it

Consider the real projective connection law μ_(A,a,b) of single-configuration-wilson-heat-metric-and-connection.md: smooth SU(2) connection A, finite a,b≥0, length heat a length_q and heat b for every analytic continuation germ. This is **not** the AL Haar measure and not the norm measure of the holomorphic Hall transform. Fix a true smooth surface S, a smoothly smeared Lie-algebra direction ξ nonzero on its interior, and a finite transverse Weyl insertion T_t: at a positive crossing p insert g=exp(t ξ(p)) between the incoming and outgoing holonomies (negative crossing inserts g⁻¹). For all g≠1 at one such point,

    μ_(A,a,b) and (T_t)_* μ_(A,a,b) are mutually singular
    on the raw SU(2) holonomy algebra, already on one resolved analytic arc.

No normal vector realizing this configuration state can belong to *any* representation implementing that one-parameter surface action strongly continuously, including a representation with extra multiplicities. Moreover on its multiplication Hilbert space the infinitesimal flux cannot be symmetric on a cylinder core containing 1, even with a multiplication correction. These are stronger than failure of flux *invariance*: replacing a pure vacuum by a positive Radon measure alone does not supply a canonical momentum.

## A single crossing suffices; virtual frames are not a loophole

Choose an oriented analytic arc through p and let its parameter at p be 0. On any countable set of endpoints of that arc, the heat law can be realized as

    U(t,r)=k_t B(t)⁻¹ B(r) k_r⁻¹.

B is a continuous SU(2) transport process: smooth transport multiplied in its parallel frame by ordinary group Brownian motion with time a times q-length; k_t are independent SU(2) heat variables at time b, independent of B. The finite laws agree by independent length increments, the group heat's inner invariance, and exact cancellation of the one shared virtual frame at every smooth subdivision. For a=b=0 the same statement uses deterministic factors. We need a version only on this countable set; no assumption of simultaneous continuum continuity in space.

Use nested intervals t_n<0<r_n→0 with all endpoints distinct, and observe the matrix mean N⁻¹Σ_(n≤N) U(t_n,r_n). Conditional on B, its independent end noise has mean c B(t_n)⁻¹B(r_n), c=exp(−3b/2)>0. B continuity, conditional strong laws for bounded independent coordinates and dominated convergence of probabilities imply the sample limit c I almost surely. With one insertion the middle product instead is

    B(t_n)⁻¹B(0) k_0⁻¹ g k_0 B(0)⁻¹ B(r_n).

Conditional on B and the **single shared** k_0, the same statistic now converges almost surely to c k_0⁻¹g k_0. In particular the normalized half trace of this limit recovers the conjugacy angle of the jump exactly. The two events use only countably many true cylinder coordinates, and are disjoint whenever g≠1, even g=−1. A smooth change of trivialization conjugates this limiting matrix by its value at p; arbitrary generalized gauge rotations at the independent endpoints need not do so. Thus we do not call each open-edge trace a closed Gauss observable.

For a one-parameter flux at ξ(p)≠0, every sufficiently small nonzero t gives such a jump. In any covariant representation a vector for μ and its shifted vector have singular configuration spectral measures and hence are orthogonal (use the disjoint Borel events' spectral projections). Their norm distance is √2 rather than tending to zero. A direct sum of translated sectors can implement a discrete flux group, and a direct integral over an orbit may even be regular, but the original sharp μ cannot then be a normal state in that regular representation.

## Infinitesimal obstruction and its size

Independently choose disjoint, shrinking, positively oriented transverse edges through *nearby distinct* points converging to p. Work in a fixed smooth local color frame and normalize ξ(p)=i n·σ/2 with |n|=1. For U=xI+i u·σ read y=n·u. The derivative of its expectation at zero tends to d=exp(−7b/2)/2: independent endpoint heat attenuates the spinor by c, the one virtual crossing frame conjugates the direction in spin one with mean exp(−2b)n, and the ordinary short transport tends to I. This derivative convergence follows directly from bounded differentiation of the two spinor factors at the insertion. At rest E y→0 and Var(y)→v_b=(1−exp(−4b))/4: total endpoint heat time is 2b, and y² on a central heat law has only scalar and spin-one channels. For the disjoint true edges their centered y_i are independent.

If a symmetric P on a core including 1 and these cylinders had [P,M_F]=−i M_(X F), then for real centered F,

    |μ(XF)| ≤ 2 ||P1|| ||F||_(L² μ).

Take F=N⁻¹Σ(y_i−μ y_i): its squared norm is N⁻²Σ Var(y_i), while the left side tends to d>0. For b>0 any finite-set realization must thus pay liminf ||P1||²/N ≥ exp(−7b)/[4(1−exp(−4b))] as the number of punctures grows. For b=0 and a>0 even one short flat-background edge of length ℓ has Var(y)=(1−exp(−2aℓ))/4, d_ℓ=exp(−3aℓ/4)/2; the lower bound is asymptotic to 1/(8aℓ). For pure point A (a=b=0) a centered zero-norm cylinder can already have nonzero flux derivative. Adding any scalar or square-integrable correction to P cannot repair these inequalities. This specializes the flux-domain question highlighted by [Sahlmann](https://arxiv.org/abs/gr-qc/0207112) to the actual non-Abelian metric/germ laws here.

## What measurements survive gauge reduction?

For b>0 a local closed experiment also distinguishes a noncentral insertion. Take disjoint shrinking *smooth analytic circles* each crossing the interior of S twice transversely, with opposite signs and the two crossing points tending to p. The unshifted closed Wilson half traces tend to 1 in expectation: there is no germ corner on a smooth circle. If g=cosβ I+i sinβ n·σ, the two crossing frames are independent even though the path is one smooth circle; its two length transports approach the identity. The limiting mean of the shifted trace is exactly

    cos²β + exp(−4b)sin²β.

Indeed the two factors are rotations of g and g⁻¹ by their respective heat frames; the normalized trace is cos²β+sin²β(u·v) with independent rotated axes of mean exp(−2b)n. Bounded independent smooth-loop copies and their Cesàro averages separate the two laws **using only closed Wilson coordinates**. This local test is insensitive at a central g or at b=0; it is not used to assert otherwise. A smearing ξ in a fixed color frame is not itself an automorphism of the singlet algebra unless its color transforms as a reference or its jump is central.

There is an intrinsic closed test without these limitations in a different geometry. On T³ take a whole nonseparating transverse two-torus with a constant central sign g=−I and start from the trivial flat A. A family of disjoint nearby analytic longitudes crossing once has mean half trace exp(−3aℓ/4), versus its negative after the jump. The germ frames cancel on the smooth circle. This is a bona fide automorphism on the closed Gauss observables; the induced quotient states are singular for every finite a,b, including b=0. A central twist across a *separating* closed surface acts trivially on all closed words, which is why no universal conclusion for all surfaces on the Gauss quotient is made.

## Exact strength threshold on disjoint, **unresolved** independent probes

There is also a positive result rather than a blanket ban on all perturbations. At flat A use a countable collection of mutually disjoint analytic arcs, with ONE whole-edge observable per arc (do not add arbitrary subarc probes). Suppose 0<T_n=aℓ_n+2b≤T_max<∞. Insert an arbitrary SU(2) element g_n at a separate interior point of each arc, and set D_n=d_K(I,g_n), in the iσ/2 metric. The two laws on these particular coarse coordinates are equivalent iff

    Σ_n D_n²/T_n < ∞;

otherwise they are mutually singular. In particular a nonzero smooth surface shift on an open patch cannot satisfy this threshold. Finite graph cylinders for positive metric heat have smooth positive densities throughout; this never implies the infinite product is equivalent. Conversely equivalence for these selected independent probes does **not** say an individual nonzero sharp insertion survives its own finer subdivisions: the one-arc experiment above shows exactly why not.

For proof put p=k_T. The shifted density q is the mixture of translates by h⁻¹gh with h distributed as k_b, of the *same* k_T; this is exact by independence of the two endpoint variables, isotropy of all length heat, and the single virtual interior frame. Let H=∫√(pq). Concavity of the square root reduces the upper bound on 1−H to a single translate. The positive heat on SU(2) has Ricci≥0; integrating the [Li–Yau inequality](https://doi.org/10.1007/BF02399203) gives ∫|∇log k_T|² k_T ≤ 3/(2T). Left/right isotropy spreads this sum equally over three orthonormal generators. Moving √k_T along a minimizing geodesic therefore yields

    1−H ≤ min(1,D²/(16T)).

For the reverse use the actual unit-quaternion coordinate Z∈S³⊂R⁴, put r=exp(−3T/4), h=exp(−2b), A²=|1−g|²=2(1−cosβ). The old mean is (r,0); the new mean is r(cosβ,h sinβ n). Their squared distance is at least r²h² A², including g=−I. The old and new squared chord deviations about the old mean sum to 2(1−r²)+r² A². Cauchy–Schwarz applied to (Z−E_p Z)(√q−√p)(√q+√p) now gives

    1−H ≥ r² h² A² / {4[2(1−r²)+r² A²]}.

Since A and D are globally comparable on SU(2) and 1−r² is comparable to T on (0,T_max], this lower bound and the upper give uniform comparability to min(1,D²/T). All individual densities are positive. [Kakutani's product theorem](https://doi.org/10.2307/1969123) proves the criterion including the finite-many-large-jumps case. When T=0 the corresponding one-edge atom can only be preserved by the identity insertion; this is not subsumed under the division formula.

Native stock Lean kernel LQG.Kinematics.ALHeatSurfaceFluxObstruction, SHA 55cc6c4be5eb48f9ddd0fe2080e8eb4d55b9910784e8b76e5ce82e670bf46809, checks exact noncommutative shared-frame insertion, SU(2) adjoint trace, the genuine two-crossing trace, and the all-angle chord identities used in the lower bound. The product measures, conditional path strong law, Li–Yau bound and Hilbert obstruction are analytic arguments as marked. No regular dynamics or flux observable is asserted for these mutually singular heat sectors.
