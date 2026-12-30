[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed clock-resource obstruction for a near-bare positive-frequency start

**Result.** In the same genuine unbounded non-erasing original four-ray model, keeping the clock's initially available physical volume finite and nonzero is not by itself enough to obtain the arbitrarily near-bare positive-frequency preparation used for the regular tetrahedron. When the original clock energy available on the first two raw actions is small compared with the tagged Lorentzian scale, *both signs* of the actual original squared-frequency constraint carry a spin-uniform nonzero fraction of every such bare-source preparation. This holds in a single physical copy for every compatible self-adjoint extension, without preparing a reflected source or averaging signs. At comparable clock energy, no arbitrarily narrowly recentered positive band can accept almost all of the bare source. For conventional uniformly bounded-spin clock copies this forces a quantitative resource threshold. It is a limitation of this near-bare protocol, not a proof of zero probability of regular geometry for other preparations.

## 1. Input, true scales and checked source estimate

Take the genuine bare stretched singlet z_j with colors (j,j,j,3j), true AL volume exactly zero, beta fixed, physical length ell fixed with ell^2=eta*j. Write H_t,V_t for the tagged original symmetric E+T and AL volume and H_s,V_s for the unrestricted ordinary separated clock stars and their true additive volume. The actual raw squared-frequency constraint on finite original histories is Theta=-2 sqrt(V_s+V_t)(H_s+H_t)sqrt(V_s+V_t). A finite genuine clock input xi_j may be entangled across clock stars; the tagged bare input chi=z_j tensor xi_j is normalized. Put
  A_j=ell*j^(3/2),  v_j = <xi_j, V_s xi_j> > 0,  S_j=v_j*A_j.

The actual two-arc Lorentzian bound in `ks-qsd-actual-stretched-lorentzian-nonzero-double-mixed-leading-channel.md` gives ||Q H_t z_j||>=c A_j, with Q the genuine outgoing two-mixed-arc radial/graph sector. This whole retained sector commutes with the true V_t, and is orthogonal to the bare tag. One may use the entire corresponding sector rather than a noncommuting magnetic-coordinate projection. The fixed true tag shell reached in at most two raw actions has D bounded (at most four extra arcs; allow the fixed temporary open generators). The true O(j^2) dimensionless full T estimate on *all* such fixed-depth near-stretched fibers (`ks-qsd-near-stretched-actual-lorentzian-exterior-transverse-trace-cancel.md`, and the fixed-collar application in `ks-qsd-actual-lorentzian-balanced-round-uniform-late-scalar-geometry-contrast.md`) gives ||H_t||_collar<=C A_j; V_t<=C eta^(3/2) j=C ell^3/sqrt(j) there. These are bounds on the maps into the required next true shell, not an assumption about the norm of a full unbounded Hamiltonian.

Require on the clock grades actually reached by these first two genuine raw actions, including the relevant images, the following uniform **resource bounds**:
  ||V_s||_collar <= C_v v_j,    ell^3/sqrt(j) <= C_v v_j,
  ||H_s||_collar <= C_h A_j.
A collar may contain every true spin/graph output on these finitely many steps. No permanent history wall or change to the source operator is made. Constants may depend on fixed beta, ell and the stated resource class, not on j or the exterior extension. A clock with very high component energies and unbounded displacements relative to these bounds is not excluded by this theorem.

## 2. A uniform centered width intrinsic to the unreflected source

Only H_t can reach Q from chi. On its image,
  Q Theta chi = -2 sqrt(V_s+V_t) ((Q H_t z_j) tensor sqrt(V_s)xi_j).
Since the two local volumes commute and V_t>=0, taking squared norms gives
  ||Q Theta chi||^2 >= 4 ||Q H_t z_j||^2 <xi_j,V_s^2 xi_j> >= 4 c^2 S_j^2.
The last inequality uses the true clock expectation v_j, not an exact volume eigenstate. Thus the variance of Y=Theta/S_j on chi is >=m>0: Qchi=0, so subtracting any scalar mean does not touch the outgoing component. The genuine collar upper bounds give ||Y chi||<=C and ||Y^2 chi||<=C^2, since each raw action is bounded by C v_j A_j on the two-step collar. Hence E(Y^2)<=M2, E(Y^4)<=M4 independently of j and extension. All are *exact original core moments* and hold with the actual unbounded graphs after the auxiliary collar is removed.

Take Y' an independent sample from this same spectral law; this is a proof device, not a second physical copy. D=Y-Y' has E D^2=2 Var Y>=2m and E D^4<=16 M4 by (x-y)^4<=8(x^4+y^4). Cauchy on the set |D|>sqrt(m) gives Pr[|D|>sqrt(m)]>=m^2/(16 M4). If both samples lie in any one interval of diameter <=sqrt(m), such a difference is impossible. By the union bound, **for every choice of spectral carrier**, including j- or extension-dependent choices,
  Pr_chi[Theta outside I_j] >= m^2/(32 M4)
whenever diam(I_j)<=sqrt(m) S_j. Consequently no state sharply supported in such an interval can have squared overlap with chi exceeding 1-m^2/(32 M4). This is stronger than observing some heavy high-frequency probability at one preselected carrier.

For the physical positive scalar momentum p=sqrt(Theta) (angular frequency in the clock variable is p/eta) a similar statement holds for any positive p interval of width <=c_p sqrt(S_j), with c_p>0 small. If its bottom exceeds C_p sqrt(S_j) then its total mass is small from E Y^2<=M2 and Markov's inequality. Otherwise its squared image has diameter <=c_p(2C_p+c_p) S_j, so the previous concentration bound applies. The result is a true frequency-resolution obstruction, not a claim that there are no low resonances.

## 3. If the actual signed clock energy is too small, even the whole positive branch loses bare mass

On the *bare* tag the two volume wings collapse to sqrt(V_s) and the genuine H_t has zero diagonal (its E and T change the graph). Hence
  <chi,Theta chi>=-2 <sqrt(V_s)xi_j,H_s sqrt(V_s)xi_j>.
In particular |E Y| -> 0 if this weighted clock mean is o(v_j A_j); the more concrete ||H_s||_collar=o(A_j) is sufficient. It is the weighted signed mean that must be small here; the comparable upper bound in section 1 still controls the fourth moment.

Choose R>0 with M4/R^2<=m/2. The elementary split Y^2<=R|Y| on |Y|<=R and Y^2<=Y^4/R^2 on its complement gives E|Y|>=m/(2R). For large j, |E Y|<=m/(4R). Thus both E Y_+ and E Y_- are >=m/(8R), where Y_- is the nonnegative negative part. Choose a>0 small and b>0 large with a+M2/b<=m/(16R). The portions of the first moment at |Y|<a or |Y|>b cost in total at most a+M2/b. Therefore for a fixed epsilon>0 independent of every compatible extension,
  Pr_chi[Theta in [a S_j,b S_j]]>=epsilon,
  Pr_chi[Theta in [-b S_j,-a S_j]]>=epsilon.
This establishes both signs *on the original single-copy bare state*, with no imposed reflection symmetry. In particular no positive-frequency state of any width can have squared overlap with this bare source >1-epsilon. It also gives a genuinely populated positive high-frequency interval, not just a negative result.

The same obstruction applies directly to tag-bare probability, rather than only to overlap with a specified joint input, **when the clock conditional on a bare tag obeys these same resource bounds**. For a normalized positive-band vector psi write (|z_j><z_j| tensor I)psi=sqrt(p) z_j tensor xi_j for p>0. Then |<z_j tensor xi_j,psi>|^2=p. Applying the proved overlap bound to this conditional xi_j controls p. If that conditional clock is only norm-close to an admitted core vector, the loss changes by at most twice the norm error in the unnormalized measurement probability. This does not assert a bound for arbitrary unbounded clock tails.

## 4. Actual clock-copy consequence at fixed macroscopic cell size

For q genuine clock stars of uniformly bounded dimensionless spins and initial per-star grades, arbitrary clock entanglement is allowed provided the mean AL volume per star in those units stays between fixed positive constants. On the common true two-step shell, each original single-site volume costs at most C eta^(3/2), original H at most C sqrt(eta); only finitely many further fundamental insertions are needed in the shell. Thus
  v_j is comparable to eta^(3/2) q,
  ||V_s||_collar <= C eta^(3/2) q,   ||H_s||_collar <= C sqrt(eta) q.
For q>=c0 j the intrinsic tag volume cost is at most a constant multiple of v_j. For q=O(j^2) the clock-H collar bound is comparable to A_j; for q=o(j^2) it is o(A_j). In the dimensionless intensive B convention of the earlier large-copy construction, B=Theta_phys/(eta^2 q^2) up to the fixed physical constants, and
  S_j/(eta^2 q^2) is comparable to j^2/q.

It follows that (i) on c0 j<=q=o(j^2), *even the full positive branch* misses a fixed fraction of the genuine bare input; (ii) on any subsequence c0 j<=q<=C0 j^2, every sufficiently narrow intensive B interval, uniformly in its chosen carrier, misses a fixed fraction. Thus for a protocol to approximate the pure bare preparation to vanishing norm error in **every arbitrarily narrow fixed intensive positive collar**, it is necessary that q/j^2 tend to infinity (under the stated conventional-clock conditions q>=c0 j). This is a necessary bound, not a sufficiency or an estimated success rate. In particular, at fixed ell and fixed nonzero bounded total physical clock volume one has q comparable to j^(3/2), landing strictly in case (i). Achieving the arbitrarily accurate/narrow preparation with these bounded local clock resources requires total physical volume growing faster than order ell^3 sqrt(j). Higher-spin drivers, much larger intrinsic clock energy, wide or differently specified preparations, or a deliberately non-bare tag can change the comparison.

The obstruction is to uniformly near-bare *positive-frequency preparation*. It does not ban macroscopic regular geometry, prove a limit for its unconditional transition yield, solve unrestricted erasing graphs, or construct full continuous elapsed proper time. `KSQSDBareClockResourceObstruction` checks the moving-carrier two-copy identity, the fourth-power comparison, and two-sign mass arithmetic. The original source/collar identification and the infinite-dimensional spectral and physical deductions are the analytic argument above.
