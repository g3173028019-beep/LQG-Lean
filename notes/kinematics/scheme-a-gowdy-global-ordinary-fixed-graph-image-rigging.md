[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Global true ordinary zero rigging on a dense original graph-image class, with the SAME fixed probes under UV removal

This uses the actual full scheme-A K_s and the globally null zero-eigenparameter result just established. It gives an ordinary unweighted (no inserted flux factor and no deletion of exceptional transverse support) test class crossing all genuine exceptional parameters, with zero-window convergence under arbitrary simultaneous removal of the original Fock interaction-tail cutoff. Unlike the previously proved compact-good-set result, the transverse profiles here may be smooth across any exceptional point. The necessary restriction is a genuine **graph image by K_s** of finite-core sections; arbitrary globally smooth probes remain unresolved. The UV cutoff retains free spectators exactly as in the original source; this is essential for proving convergence on the SAME probes rather than just matching them by the cutoff's K.

## 1. Fixed actual graph-image probes and ordinary threshold bound

On the source transverse-clock measure (1/2)dS dD, let s=|S|, restrict scalar smooth compact profiles to any compact nonzero transverse set J and compact D range, NOT necessarily avoiding the null set of exceptional s. Use genuine fixed finite-volume, finite-occupation balanced Fock core vectors u_i, and write

    G(S,D)=sum_i g_i(S,D) u_i,
    F(S,D)=K_s G(S,D),
    F_M(S,D)=K_(s,M) G(S,D).

The g_i are ordinary smooth compact scalar functions. These are perfectly legitimate ordinary kinematical Hilbert sections: on the common finite source core K_s u_i depends polynomially on s on each sign branch; all actual original created occupation tails lie in the Hilbert norm. The resulting F has no artificial |D|^(1/2) or other flux-clock weighting. Distinguish its fixed full operator definition from the auxiliary approximant F_M for the proof.

Put y=D²/(2 gamma²). For the actual cutoff matched F_M, spectral calculus of the actual K_(s,M) gives the ordinary zero-window pairing using the positive multiplier lambda² r_eta(lambda+y) against each u_i's actual spectral measure. Here r_eta(t)=eta/[pi(t²+eta²)], or the ordinary sharp symmetric indicator of [-eta,eta] divided by 2 eta. At total energy zero, for real lambda and y>=0 the exact scalar inequality

    lambda² <= 2(lambda+y)²+2y²

implies lambda² r_eta(lambda+y) <= C eta+2 y² r_eta(lambda+y), both for the Poisson and sharp choices. The true small D region |D|<=delta has Jacobian dD proportional to y^(-1/2)dy on each sign. Consequently for EVERY real lambda,

    integral_|D|<=delta lambda² r_eta(lambda+y) dD
       <= C[eta delta + delta³],

since y^(3/2)<=C delta³ in that region and the genuine ordinary normalized kernel has unit full-line mass. This is a uniform scalar bound independent of lambda, s, cutoff and eta. Apply the spectral theorem, positive Cauchy inequality for the finite number of g_i coefficients and their uniform bounds, and integrate S over J: the true matched-probe positive small-clock zero-window contribution is at most C_G(eta delta+delta³). The same result holds with full K_s and F. This proof uses zero TOTAL energy only; it gives no claim of a continuous ordinary density throughout a neighborhood of nonzero total energies. The direct limiting coarea small-D contribution is bounded by C_G delta³, since on negative lambda with |lambda|<=delta²/(2 gamma²) its weight is lambda²/ sqrt(|lambda|)=|lambda|^(3/2).

Away from D=0 insert a smooth ordinary scalar cutoff for |D|>=delta. The exact D coarea after changing to y turns each test pair coefficient into a bounded smooth compact function of y (with bounded derivative on its compact support separated from zero), extended by zero to the real line. The energy multiplier after integrating D is lambda² times its convolution with r_eta at -lambda. As eta↓0 this converges uniformly in real lambda and parameter S to the bounded continuous coarea multiplier: on a fixed lambda compact use uniform continuity of the smooth coefficient; outside a sufficiently large compact, compact clock support gives lambda² r_eta(lambda+y)<=C eta for Poisson and zero for the sufficiently narrow sharp kernel. Thus multiplication by lambda² causes no global spectral boundedness issue. The actual common-core strong resolvent K_(s,M)→K_s (with original full spectators) and bounded convergence in S give the away-D limit for any simultaneous eta→0, M→∞. Then let delta↓0 using the preceding true bound. Polarization gives all off-diagonal matched-test limits. This already proves ordinary coarea at exactly zero for F_M→F, with no need of the global zero-eigenparameter nullity for the scalar estimate itself.

## 2. The SAME fixed full probes: exact high-spectator error control

It remains to justify not switching the probes along with the UV cutoff. Merely Hilbert-norm convergence F_M→F would be insufficient to bound the narrowing ordinary spectral window. Here the true original cutoff definition supplies the needed stronger result.

Each u_i is a fixed bare finite-occupation core vector; choose M_0 larger than every occupied pair mode in their finite supports. The original full balanced Fock interaction is

    H_int = sum_(m>=1) [N_m + a_m a_-m + a_m^* a_-m^*]/m.

The actual cutoff keeps all free spectators and removes precisely the interaction terms m>M. For M>M_0 the omitted number and annihilation terms annihilate every u_i. Hence

    (K_s−K_(s,M))u_i
         = s² v_(i,M),
    v_(i,M)= diag(B_(0,n)) sum_(m>M) a_m^* a_-m^* u_i/m.

These v_(i,M) are fixed Hilbert vectors independent of s. They have norm² bounded by C_i sum_(m>M)m^-2=O_i(M^-1): the high pair modes start empty, different created pair modes are exactly orthogonal, and the genuine bare coefficient B_(0,n) is bounded on their fixed finite volume supports. This respects the actual conserved balance; pair creation has zero net momentum.

On the ENTIRE reducing cutoff sector with such high spectator pairs, the conserved free-spectator H0 contribution from modes m>M is at least 2(M+1). Those exact occupation labels never change under K_(s,M): T moves actual volume only, A_n H0 is diagonal in every spectator, and the retained Hint cutoff acts only on m<=M. Consequently when M exceeds the finite defect energy threshold T_0 of the actual large-transverse corrected-pencil theorem on J, its genuine finite defect projector P_bad=1_(n<=N+1) tensor 1_(H0<=T_0) is identically zero on this reducing spectator sector, at ALL volumes. Both the original cutoff and its corrected auxiliary coincide there, including all true nonreal resolvents. This crucially uses the actual spectator-retaining cutoff, not a projection that throws those states out of the Hilbert space.

Furthermore the true fixed correcting operator is diagonal in these same occupations, so the sector reduces both. The already proved uniform ordinary spectral average of the actual corrected finite-defect family on arbitrary compact J therefore applies unchanged to the *original* K_(s,M) readouts of each v_(i,M). Its constants are independent of M and eta (and y>=0). The scalar profile coefficients s² g_i(s,D) are bounded on the compact support. Using finite-sum Cauchy and integrating D over its fixed compact range gives for the actual full-constraint cutoff zero-window form

    <F−F_M, r_eta(C_M)(F−F_M)> <= C_G / M,

uniformly eta>0 on this chosen support, for Poisson windows. For sharp windows use 1_(|t|<=eta)/(2 eta)<=pi r_eta(t), which suffices for this positive upper bound. Notice that the source F−F_M is literally the fixed-probe missing interaction tail, not an imposed high-charge projection of the physical constraint. Although the net pair charge is neutral, the conserved FREE occupation above the actual cutoff excludes the finite defect exactly, which is what makes the estimate work.

Now apply Cauchy–Schwarz in the positive zero-window seminorm. The matched F_M norm is uniformly bounded as eta↓0, by section 1's near-threshold estimate plus the bounded away-threshold multipliers. The fixed F norm has that bound plus the O(M^-1/2) error in this same seminorm. Cross terms of their difference therefore vanish as M→∞ independently of the shrinking window. Hence the SAME fixed original F and the full K_s have the same limiting ordinary zero coarea pairing for ANY joint M→∞,eta↓0. Polarization proves the result for two different fixed graph-image probes. No assumption of finite ordinary density for an arbitrary neutral-sector source enters the mismatch part; the finite defect is avoided by the actual conserved high free spectator labels only for the error vectors.

## 3. Dense ordinary test domain and complete regular physical image

By the global exact zero-eigenparameter nullity theorem, ker K_s={0} for almost every s>0. The above fixed graph-image class F is dense in the original ordinary kinematical space on nonzero S. To verify this rather than infer it from a formal range, suppose a square-integrable section f is orthogonal to every such F. Take a countable dense set of true finite core vectors (finite rational combinations of the spin/Fock tests). For each u_i, arbitrary compact smooth scalar g_i(S,D) imply <f(S,D),K_s u_i>=0 almost everywhere. The matrix functions are measurable and locally integrable by the actual core graph action. Intersect the countably many full-measure sets. At each such fibre the fixed u_i form a graph core of the actual self-adjoint K_s, so f(S,D) is orthogonal to its entire range and therefore belongs to ker K_s. It is zero almost everywhere by global nullity. This establishes density without deleting a neighborhood of the exceptional set in the smooth S profiles.

The resulting positive ordinary physical pairing is precisely the true zero coarea on the regular negative spectral branch lambda<0, including both D signs and the original 1/2 dS dD convention and usual full group-average normalization. On graph-image vectors it carries the lambda factors from their definition; their squared physical density near threshold is suppressed by |lambda|^(3/2), as derived, not by changing the canonical clock measure. There is no degenerate endpoint sector after actual transverse integration by the proven zero-eigenparameter nullity. The completed physical image of this dense test span is the entire regular negative spectral space: first restrict any target physical section to compact nonzero S and compact negative lambda interval separated from zero. On this interval the true Jacobian and multiplication by lambda have bounded positive modulus and bounded inverse. The already established ordinary spectral direct-integral/coarea test construction using compact smooth scalar profiles and fixed core vectors is dense there (actual strong spectral projection, and local bounded equivalence of the Jacobian norm). Multiplication by lambda does not reduce this image: on-shell lambda^-1 is the bounded smooth coefficient -1/y away from the threshold and can be inserted in the ordinary smooth compact D profiles with a cutoff inside that negative band. Finally increase these compact bands to exhaust the true regular spectral space. The true scalar square-root frequency dynamics on it is unchanged.

Thus global ordinary rigging at exactly zero has a legitimate dense FIXED test class, including profiles through arbitrary exceptional transverse points with no artificial D-flux factor, and complete regular physical Hilbert image. This is stronger than merely working on compact good parameter sets or allowing matched UV-dependent probe definitions. It does NOT prove ordinary integrability/continuous total-energy densities for every arbitrary globally smooth finite-core-section probe not in this graph-image class, nor for parameter-localized probes with uncontrolled norms. Such a general probe can still encounter a true neutral threshold-resonance singularity; the graph-image construction is a justified dense original domain, not an assertion that those other ordinary states have finite physical norm. This distinction is especially important at a genuine quadratic threshold tangency.

**Verification boundary.** Lean checks the exact scalar energy-split inequality and high-spectator defect-exclusion arithmetic. The zero-window coarea estimates, actual spectator-reducing-sector cutoff error and dense original graph-image argument are analytic using the full-source finite-defect and global-nullity proofs already independently audited.
