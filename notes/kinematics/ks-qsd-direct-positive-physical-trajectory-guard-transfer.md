[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A direct physical-time comparison theorem: only the real geometric leakage of the positive clock path is needed

The enlarged nonerasing history chart established the correct per-star depth cost for finite physical field displacement, but its sufficient true/proxy comparison assumed regularity throughout a long *auxiliary Fourier time*. That is stronger than observing regular geometry in the actual positive-frequency evolution. On the same original ordinary QSD plus selected homogeneous scalar, this new comparison removes that artificial auxiliary-path hypothesis. It suffices to control the integrated probability/norm of low-spin, wrong-volume or high-spin escape of the **positive-clock trajectory itself**. It therefore separates graph cutoff errors from a physically interpretable regularity diagnostic, and provides a clear conditional route to fixed-physical-scale refinement.

## Actual bounded finite-graph pairs and their positive solutions

Fix each physical mesh first, with genuine no-erasure radial graph cutoffs R_i=O_mesh,T(j) chosen large enough for the per-star propagation estimate. Take A_j=Lambda_(true,j) the actual ordinary fractional-volume densitized finite matrix with this actual principal history cutoff (and all true magnetic channels), B_j=Lambda_(smooth,j) the bounded proof proxy with the genuine inner-spin and volume regular collars from the enlarged depth construction. Both are finite self-adjoint operators on the SAME actual retained Hilbert space. For each fixed mesh,T the unrestricted A_j norm is at most C_(mesh,T) j^m for a fixed finite power m; one may take the conservative previous raw estimate m=7 with enlarged fixed spin-ratio constants. The norm of B_j is bounded there independent of j. These estimates do not depend on the exponentially large number of real retained history states.

Choose inner and outer regular spectral windows Q and P, each a product of per-star windows in the true normalized active inner-germ Casimirs and signed AL cubic. These are commuting observables (the cubic preserves the inner spin quartet), including between distinct old stars; Q is strictly inside P by a fixed width in each relevant observable. The genuine raw/regular word comparison gives for arbitrary retained input xi
     
    ||(A_j−B_j) xi|| <= epsilon_j ||xi|| + C j^m ||(1−P) xi|| ,
     
where epsilon_j=O_N(j^-N) for all fixed N. Indeed on P the original fractional-volume word equals its smooth continuation across all required finite shifts up to separated spectral errors to arbitrary power in j, and the inner spin caps are identically one there with an ample finite fundamental shift margin. The same genuine row/column bound and higher commutator argument used before supplies this norm estimate on the full actual retained chart. The remaining actual raw polynomial norm is only applied to the exterior probability. No estimate based on the dimension of the non-erasing chart is hidden here.

Choose a real compact smooth frequency g(x) exactly sqrt(x) on a collar containing the support of a compact positive-input spectral f(x) (supported strictly in x>0). Outside this collar g is merely an analysis function. Then the true *physical* chosen solution of the homogeneous quadratic constraint is
     
    y_A(phi)=exp(−ij phi g(A_j)) f(A_j) u_j ,
     
for the genuine initial seed u_j. On this spectral support g(A_j) is exactly the positive root, not a replacement clock. The physical p sign and units ell² in P_phys are unchanged. Define y_B identically with B_j. Success of the initial positive filter on the stated preparations is bounded below at each fixed physical mesh before taking its old-spin limit (as previously proved).

## An arbitrary spectral derivative can be compared without auxiliary-time propagation

For any smooth compactly supported scalar h and finite self-adjoint A,B, use its almost-analytic extension
     
    htilde(x+iy)=chi(y) sum_(r=0)^p h^(r)(x)(iy)^r/r!
     
where chi=1 near y=0 and compactly supported in a fixed strip. Then |partial_bar htilde|<=C_h,p |y|^p near the real axis; all other derivatives have compact support away from it. Integrate the scalar Cauchy–Pompeiu identity against the two actual finite spectral resolutions; their difference and the exact resolvent identity yield
     
    h(A)−h(B)=sign/pi integral partial_bar htilde(z)
                  (z−A)^−1 (A−B) (z−B)^−1 dx dy .
     
The irrelevant common sign depends on the orientation convention for this integral. This is valid on all retained vectors, without a uniform norm assumption on A, because the self-adjoint resolvents have norms <=1/|y| and the extension is arbitrary fixed order. The identity does not compare their Fourier propagators at all.

The crucial point is to control the exterior spin/volume leakage of the B-resolvent input **from its unweighted physical-state leakage**. For each guarded local observable O (normalized spin Casimir or signed cubic), the smooth full-word proof gives bounded ad_(jO)^r B_j for every fixed r, uniformly in these cutoff depths at fixed mesh. The normalized active spins are compact on every inserted soft-cap word, and the signed cubic/volume functions and Casimir commute with the all-star volume wings. Thus these bounds hold even when previous endpoint counts exceed j. On the entire actual retained chart outside the caps the same normalized commutator vanishes or has bounded shifted cap support. For the resolvent R_z=(z−B_j)^−1, differentiation of the inverse gives ad_(jO) R_z=R_z ad_(jO)(B_j) R_z. Iteration gives a finite sum of at most r such bounded commutator insertions separated by resolvents, and
     
    ||ad_(jO)^r R_z|| <= C_r |y|^(-r-1)   (0<|y|<=1).
     
For two O spectral sets separated by a fixed margin (hence j O sets separated by a constant times j), the separated Sylvester inverse estimate bounds their resolvent cross-block by the last norm times C_r j^-r. One-sided ordered intervals give the standard exponential integral inverse; split the exterior into its upper and lower component. This works for any local Casimir/signed-volume spectral window, without assuming a discrete uniform gap of B_j. Sum over the finitely many commuting regular projectors at this fixed mesh. Splitting a vector before applying the B-resolvent now gives
     
    ||(1−P) R_z xi|| <= C_r j^-r |y|^(-r-1)||xi||
                           + |y|^-1 ||(1−Q) xi|| .
     
In particular one need not assume that every exponentially reweighted physical state remains regular, which would be a significantly stronger dynamical input.

Combine this with the actual raw/proxy comparison and resolvent norm of A. Choose the almost-analytic extension of order p>r+2 so the inverse imaginary powers are integrable, and r arbitrarily large against the fixed raw exponent m (and one actual physical-time factor j). The resulting state-dependent comparison is
     
    ||(h(A_j)−h(B_j)) xi||
       <= C_h,N j^-N ||xi|| + C_h j^m ||(1−Q)xi|| ,
     
for any fixed N, at the same fixed physical mesh and time-cutoff family. There is no uncontrolled derivative of a norm comparison between two unknown raw dynamical states. Both f and the real compact g defining the true positive branch meet these hypotheses.

## The actual physical-time leakage criterion

The initial true/proxy filter difference has exactly the above bound with h=f, xi=u_j. The ordinary unitary Duhamel identity in the physical field displacement (not auxiliary Fourier time) gives
     
    ||y_A(phi)−y_B(phi)|| 
       <= ||(f(A_j)−f(B_j))u_j||
         + j integral_0^|phi| ||(g(A_j)−g(B_j)) y_B(s)|| ds .
     
Since g is real both sides use actual unitary evolution in their respective matrices, and on the physical positive support this is the true square-root frequency. Define L_j(phi)=||(1−Q)y_B(phi)||. It directly measures escaping the actual regular-spin/volume windows on the selected positive-frequency path, not a different Hamiltonian flow. With the preceding comparison,
     
    sup_(|phi|<=T) ||y_A(phi)−y_B(phi)||
       <= o_j(1) + C j^m ||(1−Q)u_j||
                 + C j^(m+1) integral_0^T [L_j(s)+L_j(−s)] ds .
     
The stated seed is old-spin regular localized to arbitrary moments, or can be projected into Q initially by a negligible amount as in the previous volume guard. At each fixed mesh the positive normalizations are bounded below. Thus a sufficient actual physical leakage requirement is
     
    integral_0^T [L_j(s)+L_j(−s)] ds = o(j^(-m-1)).
     
For example when m=7 an O(j^-9) uniform NORM leakage suffices (its corresponding uniform probability would be O(j^-18)). Less restrictive integrated leakage is explicitly allowed. No Fourier-time regularity condition enters. The proof even applies to a cutoff family whose depth exceeds j by the required fixed multiple: it uses only actual non-erasing graph consistency and the true high active-spin collar, not the old deterministic depth<j safety bound. At the chosen fixed physical mesh this gives a quantitative finite positive-root physical-time norm comparison. The earlier per-star proxy depth cone means that its physical reference evolution is itself stable with respect to larger non-erasing cutoffs, including this measurable leakage up to superpolynomial errors, so the criterion is not tied to an arbitrarily frozen cutoff value.

In the fixed-physical-volume refinement regime choose first the desired physical T and corresponding R_i~j(1+T/ell), then test this ACTUAL regularity estimate on the physical proxy evolution for each physical mesh. If a family meets it, all actual true positive constrained evolutions on that family converge to the respective physical proxy paths and their bounded geometry/clock readouts agree. The previous auxiliary path condition is no longer an additional obligation. This exposes the remaining genuinely physical question: does the chosen nonuniform regular state preserve true inner-spin and AL volume guards on that physical time? The present result is conditional on that one trajectory condition; it does not prove it uniformly as ell→0, reconstruct the discarded erasure sectors, or assert convergence to Einstein metric evolution. It supplies the exact quantitative state-norm implication needed for such a proof. The Lean leaf checks the noncommutative resolvent/inverse identities, two-way split and leakage power algebra; the almost-analytic spectral comparison, separated resolvent estimates and Duhamel transfer are mathematical analysis on the actual original finite matrices.
