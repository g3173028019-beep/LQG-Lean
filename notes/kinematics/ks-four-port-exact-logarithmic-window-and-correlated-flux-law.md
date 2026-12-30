[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact onset of finite-spin breakdown for the invariant four-flux shape pulse

The preceding proof guaranteed the SU(1,1) approximation before (½−δ)log d and forced failure well after log d, d=2j. That gap is avoidable. For the actual four-valent Gauss state starting in the maximal pair intermediary the **necessary and sufficient** condition for full state-norm convergence at arbitrary pulse times t_d is
                          d exp(−|t_d|) → +∞.
The threshold is log d with an O(1) critical window, not half the logarithm. The reason is the fixed alternating phase of the true squeezed wave; taking absolute values before combining neighboring Jacobi coefficients loses a power of its typical spin. This is not a second independent model or an assumption about its nonlinear gravity time.

Let a_n=(n+1)/2, δ_n=α_{n,d}−a_n, δ_{−1}=0. For 0≤n≤2d/3 put J=d−n and L_n=(n+1)(2d+1−n)/(4d). The preceding exact finite matrix gives α²=L_n²[1+1/(4J²−1)]. Therefore δ_n=(1−n²)/(4d)+O((n+1)/d²) uniformly there and in particular |δ_n−δ_{n−1}|≤C(n+1)/d. This uses J≳d, not a Taylor series near the singular bottom J=0.

For s≥0 write the exact continuum solution as c_n=(−i)^n a z^n, z=tanh(s/2), a=sech(s/2). In row n its Jacobi mismatch is bounded by a z^{n−1}|δ_{n−1}−z²δ_n|. For z≥1/2 the interior norm is thus dominated by C/d times the L² geometric expectation of (n+1)+(1−z²)(n+1)², i.e. at most C/[d(1−z²)] using the known second and fourth geometric moments. Handle n=0 directly and the finite interval z<1/2 by the earlier elementary error estimate C/d; the same bound results. The subtraction is essential: arbitrary non-staggered states do not have this estimate.

The near-cap jump in Jacobi entries must **not** be discarded. Choose a uniformly Lipschitz cutoff χ(n/d), equal to one below d/3 and zero before 2d/3. Compare to the finite approximation of χc rather than c itself. The exact residual is χ(K−K_d)c+[χ,K_d]c. In the cutoff transition α=O(d) but it multiplies a difference of χ of size O(1/d); the commutator is consequently ≤C times the L² norm of the tail n≥d/4. That tail is bounded by exp(−c₀d e^(−s)), because its squared geometric mass is z^(2⌈d/4⌉) and 1−z²=sech²(s/2)≥e^(−s). The same bound controls discarding (1−χ)c at the final time. Time reversal gives the same estimates for negative s.

Duhamel now gives, with y=d e^(−|t|), constants independent of the scale,
‖e^(−itK_d)|0⟩−e^(−itK)|0⟩‖ ≤ C[(e^|t|−1)/d + e^(−c₀y) + ∫_y^∞ e^(−c₀v)dv/v].
Indeed ∫ cosh²(s/2)ds/d is bounded by the first term, and the tail time integral follows by the change of variable v=d e^(−s). This proves the sufficient direction even when y→∞ very slowly, without an unexamined factor d multiplying the small cap tail.

The converse is purely observable support: finite AL state has n≤d with probability one, whereas the infinite ladder has probability tanh^(2(d+1))(|t|/2) above d. If t=log d+τ this probability→exp(−4e^(−τ)), strictly positive for each fixed τ. More generally on a subsequence with bounded y (d→∞ automatically |t|→∞), extract y→y_*∈[0,∞); the missed mass tends exp(−4y_*)>0. The state difference is at least the square root of this missed probability. If y→0 the overlap goes to zero. This proves necessity and identifies a physical obstruction, not merely loss of an estimate. The finite critical profile *inside* the cap, including any reflection from J=0, has not been identified by this argument.

As an observable corollary, when |t_d|→∞ and y→∞ the two true Gauss squared fluxes, each multiplied by sech²(t_d/2)/j, converge jointly in law to (E,E), E a unit exponential variable. Norm convergence controls bounded tests of the moving rescaled n; the geometric law gives (1−z²)n⇒E. The exact readout n+½+(n−n²)/(2d) differs on this scale by o_P(1), since d(1−z²)→∞. It is a correlated quantum geometry fluctuation, not two independent classical noises. At the critical scale the unbounded linearized readout cannot be transferred without treating finite spin.

**Grade.** Lean checks the exact cleared finite-entry correction, its first difference and true neighboring-wave cancellation, cutoff commutator and finite geometric cap algebra. The uniform estimates, log equivalence and joint limit are analytic using the previously derived exact four-leg matrix.
