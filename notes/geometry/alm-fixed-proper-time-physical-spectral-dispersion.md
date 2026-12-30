[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True finite nonzero proper-time dispersion of the original physical ALM state

The earlier marked contact-word limit controlled each compact *scaled* time interval, not a fixed nonzero original dust time as k grows. There is nevertheless a conclusion at actual macroscopic time without exchanging these limits. On the original positive-norm common-QSD/Master sectors, a fixed-width proper-time window samples the genuine full ALM unitary over an unbounded number of independent physical history directions. A fixed-rank coherent-geometry history code cannot carry an appreciable fraction of the sampled state. The conserved original metric calibration remains sharp at every clock time. Both dust and strictly positive scalar time admit this result.

## 1. Actual source and actual finite-color spectral measure

Keep the original sector-preserving self-adjoint local realization H_(D,k), integer colors, rigid nondegenerate tetrahedral core and actual normalized coherent bare vector psi_k from qsd-master-alm-retargeted-link-scaled-clock.md. The local physical norm is the original invariant graph/intertwiner norm, with exact weak-QSD/Master point membership. Other old stars may be included in the actual commuting-factor product realization. No factor of the original ALM generator is turned off.

Write A_k=H_(D,k)/(hbar sqrt(k)). Its genuine unitary at the original dust clock T is U_k(T)=exp(-i T sqrt(k) A_k). Let mu_k be the actual spectral probability of A_k in psi_k. The fixed-word Duhamel comparison and the actual reduced-free-product contact law in alm-dust-graph-word-spectrum-and-escape.md prove weak convergence

    mu_k -> mu,         dmu(x)=rho(x)dx,

where the determinant scalar translates the law, which has bounded density and compact support. This statement is only about the spectral measures of the actual source, not an infinite-word norm convergence of operators. It does not require a free-product approximation to any trajectory at large scaled time.

For scalar time use instead the different original positive-root generator H_(phi,k), ordering and realization in alm-massless-scalar-positive-square-root-clock-and-all-contact-response.md. Prepare the genuine positive pre-root spectral packet discussed there: a band strictly separated from zero of positive limiting probability, with boundary of limiting measure zero. For the normalized packet the scaled scalar frequency law of H_(phi,k)/(hbar k) converges weakly to a measure with density on positive frequencies. Indeed its limiting signed source g=ell+X has absolutely continuous law; f(g)=c sqrt(g) is monotonically smooth and invertible on the chosen compact positive band, so its pushforward has bounded density. At finite k there is no use of a square root of the dust operator. Excluding the zero part is necessary: the positive-part map without restriction can have an atom of positive limiting mass at zero. We do not assert this conclusion for that atom.

In either case write lambda_k=sqrt(k) or k, respectively, and mu_k for the corresponding actual normalized spectral law. The source unitary at actual clock u is exp(-i u lambda_k A_k). In the scalar model this is the original scalar-field clock, not asserted to coincide with dust proper time or geometric proper time. All estimates below are for these actual clocks, not for u scaled by lambda_k.

## 2. Uniform energy anti-concentration

For positive delta let q_k(delta)=sup_x mu_k([x-delta,x+delta]). Weak convergence to an atomless probability implies uniform convergence of its distribution functions. A short proof is to choose a finite increasing partition of a compact interval on which every increment of the continuous limiting distribution function is small, and use tightness to control the two tails; convergence at the partition endpoints and monotonicity give the uniform bound. For closed intervals their probabilities are the right-end distribution value minus the left limit at the left endpoint. Continuity of the limiting function therefore gives

    limsup_k q_k(delta) <= 2 delta ||rho||_infty.

More generally q_k(delta_k)->0 for any delta_k->0, by first bounding delta_k by any fixed positive delta. This step imposes NO absolute continuous density or spectral-spacing hypothesis on mu_k itself. Finite-color atomic measures are allowed; every individual atom must have weight tending to zero along this sequence.

## 3. Actual fixed-window state and a stronger norm bound

Let I_k=[u_k,u_k+L] have arbitrary start u_k and fixed L>0 in the ORIGINAL clock units. The exact physical averaged density on the true source Hilbert is

    R_k = (1/L) integral_I_k |U_k(u)psi_k><U_k(u)psi_k| du.

The integral is a positive trace-class operator with trace one: the rank-one projectors depend continuously in trace norm, and each is a normal positive physical state. This models uncertainty or averaging over a physical clock window, not irreversible fundamental decoherence. It lies in the actual cyclic subspace of psi_k. In its faithful spectral representation L2(mu_k) with psi_k represented by 1, its integral kernel is

    K_k(x,y) = (1/L) integral_I_k exp[-i lambda_k u (x-y)] du.

At all x,y the kernel has modulus at most one; for x!=y direct integration bounds it by 2/(L lambda_k |x-y|). The start u_k produces only an extra diagonal-unitary phase. Consequently for every delta>0

    sup_x integral |K_k(x,y)| dmu_k(y)
         <= q_k(delta) + 2/(L lambda_k delta) = b_k(delta) .          (1)

The same bound holds for the columns since the kernel is Hermitian. The integral Schur bound follows directly from weighted Cauchy-Schwarz:

    |(R_k f)(x)|² <= [integral |K_k(x,y)| dmu_k(y)]
                           [integral |K_k(x,y)| |f(y)|² dmu_k(y)],
    ||R_k f||² <= b_k(delta)^2 ||f||².

On the orthogonal complement of the cyclic subspace R_k vanishes. This proves the uniform physical operator bound

    ||R_k|| <= b_k(delta),     ||R_k|| -> 0.                         (2)

For the limit take k->infinity at fixed delta, then delta->0; alternatively choose delta=lambda_k^(-1/2), for which the first term tends to zero by the preceding anti-concentration lemma and the second does too. The same proof permits shrinking clock windows L_k such that L_k lambda_k->infinity, simply take delta=(L_k lambda_k)^(-1/2). No upper bound on the actual finite-k generator, infinite-layer estimates, or a comparison of its solution with a word polynomial for growing scaled time is used. Equation (2) follows from the spectral theorem of the unchanged original source, even at fixed nonzero proper time.

## 4. Operational consequences

For ANY true finite-rank orthogonal projection P_k on the actual physical Hilbert (different probe vectors, old spin magnetic modes or even graph-containing superpositions may be selected at each k), the exact average occupation satisfies

    (1/L) integral_I_k ||P_k U_k(u)psi_k||² du
        = Tr(P_k R_k) <= rank(P_k) ||R_k||.                         (3)

Thus a uniformly fixed-rank physical coherent-word probe has vanishing average probability over every finite real-clock window, even one not containing the preparation time. This includes the bare coherent return probe and arbitrary fixed finite collections of other normal geometry wave packets. More generally, to keep average capture probability at least p>0, the accessible rank must be at least p/||R_k||, which tends to infinity. A finite-dimensional energy-refinement code with a rank bounded independently of k cannot approximate the entire actual finite-proper-time history of this packet in mean square. This statement does not exclude a sequence of growing-rank codes, a time-dependent rank-one probe following the exact unitary, or retention of finite-rank *subsystems* after tracing out other factors.

For every epsilon>0 the fraction of original clock times where the fixed-rank probability exceeds epsilon is at most rank(P_k)||R_k||/epsilon. This proves escape in time measure without introducing a classical stochastic process of graph histories. Along a subsequence with summable rank-bound error for a specified uniformly finite-rank probe sequence, the same statement holds for almost every physical time by the elementary Borel-Cantelli lemma on each fixed finite window. No limit at every pointwise chosen nonzero time is inferred: for example narrow revivals could still occur. A projection on all arbitrary angular states of bounded graph depth may have growing rank in k; (3) alone does NOT prove escape from that projector at fixed proper time.

The purity also tends to zero, Tr(R_k²)<=||R_k|| Tr(R_k)=||R_k||. The effective participation dimension 1/Tr(R_k²) diverges, and spectral entropy is at least -log||R_k||, possibly infinite at an individual k. These are properties of the time-averaged normal density, not entropy generation in the exactly pure unitary trajectory. They constrain a clock-resolution comparison of coarse and fine energy histories at actual macroscopic times even when the exact finite-k spectral type has not yet been identified.

The honest original conserved geometry is available simultaneously. Choose the rectangular tetra core of alm-unordered-orthoscheme-metric-calibration.md. The four original old-link area Casimirs are fixed throughout the source sector. Their actual nondegenerate intrinsic calibration remains sharp along every exact trajectory U_k(u) and hence on R_k, including the positive scalar spectral preparation. On a rigid old graph these are invariant geometric readouts; alternatively their unlabeled histogram is symmetry invariant. This proves there are physical history directions growing without bound under finite clock resolution while these actual coarse intrinsic measurements remain unchanged. It does NOT prove that the dynamical grouped area/AL interior volume remains concentrated at every such unscaled time. This is exactly the distinction between true conservation of the core metric estimator and the short-clock regularity of interior geometry.

## 5. Verification boundary

ALMFiniteProperTimeMixing.lean kernel-checks the finite positive weighted-row estimate, near/far mass bound, squared separated-frequency inequality, finite-rank summation and phase-norm invariance. The actual full generator spectral input is from the cited earlier original-sector constructions; the weak-limit anti-concentration, integral spectral kernel, Schur bound and finite-real-clock consequences are analytic above. This is a physical finite-time result at the level of normal density and bounded finite-rank observables, not a proof of a pure-state macroclock GR trajectory, pointwise finite-depth escape, essential self-adjointness or unrestricted physical refinement.
