[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual common-Cartan double-polar exclusion at a coherent nonroot site and full regular source output J^-31

For the same fixed genuine normalized regular LS source product X in the original 24-cell Lorentzian EPRL transfer, the COMPLETE ordinary unrestricted output now satisfies

    ||T_h X|| <= C_epsilon J^(-31+epsilon) (1+log J)^B.        (1)

This improves the preceding J^(-173/6+epsilon) actual full source norm bound, and rests on a new analytical fact about the prepared invariant's physical two-spin reduced density. At ANY regular source site, the two actual noncollinear macro coherent face directions prevent simultaneous near-polar occupation of both physical rim magnetic legs along a COMMON axis. The genuine Lorentz Cartan compressions of those legs have exactly the SAME relative group normal geometry. Consequently the site Hilbert-Schmidt overlap is exponentially suppressed outside a true relative-normal Gaussian neighborhood of width J^-1/2, with an explicitly integrable noncompact envelope. The entire site HS norm gains J^-1/4 (not merely the preceding trace-envelope J^-1/8). No outgoing shape regularity is imposed and no measured intermediate variables or shape projection appear. We retain all true original radial, color and invariant-tag sums and noncompact integration. This is an upper on actual prepared input response, not the source-free principal occupation itself.

## 1. Strong two-sided actual pair spin concentration of a strictly regular source

Consider any two of the four genuine source face spins j_a,j_c in a uniformly nondegenerate closed compact intrinsic LS source tetra with macro dimensions comparable to J. Its actual normalized coherent directions n_a,n_c are bounded away from both equal and antiparallel on the compact patch (distinct nondegenerate tetra face planes share an edge but cannot be parallel). Put

    R=|j_a n_a+j_c n_c|.

There is c0>0 uniform on this patch such that

    |j_a-j_c| + c0 J <= R <= j_a+j_c - c0 J.                 (2)

For example both differences follow by squaring the resultant and using the strict margins of 1+cos theta and 1-cos theta, divided by a denominator of order J. Choose a fixed smaller interior total-spin interval with endpoints |j_a-j_c|+c0 J/2 and j_a+j_c-c0 J/2. Denote its actual total-pair Casimir projection by P_good.

First consider the actual RAW coherent pair v_a tensor v_c. In the direction of its resultant unit vector the total magnetic component is an ordinary sum of independent bounded spin-half measurements, of mean R: each spin-j coherent vector is the symmetric tensor product of 2j identical spin-half vectors. Total pair spin s and this component commute, and if s is below the chosen interval then its magnetic value in every direction is at most s. The ordinary bounded-variable Hoeffding bound therefore gives exponentially small total probability of all such lower s. This is the original low-pair-spin argument, now using the positive distance from |j_a-j_c| in (2).

We also need the upper tail, which follows directly from the true compact spin-s coherent resolution. For each allowed s there is one V_s component of V_ja tensor V_jc. In that irreducible component let |s,u> be its genuine highest-axis coherent vector. With probability sphere measure, P_s=d_s integral |s,u><s,u| du by Schur's lemma. Every such vector belongs to the total magnetic eigenspace with M_u=s. For any unit pair state v we thus have the exact inequality

    ||P_s v||² <= d_s sup_u Prob_v(M_u >= s).                 (3)

In the raw coherent pair the total M_u is still a sum of independent bounded spin-half outcomes, and its mean is u dot (j_a n_a+j_c n_c)<=R for ALL unit u. From (2), every s above the chosen interval exceeds R by at least c0 J/2. The same actual bounded-variable concentration gives the uniform upper bound exp(-cJ) in (3); summing over the O(J) possible s and the d_s factors leaves an exponential. We have therefore proved raw pair total-spin concentration into the genuine strict interior P_good with error O(exp(-cJ)) on both sides.

Now normalize the actual four-leg LS invariant projection I of the full raw coherent product. Its compact invariant projector commutes with the true pair Casimir spectral projector; it cannot increase the unnormalized bad component. Its squared normalization is of order J^-3/2 by the previous nondegenerate closure Gaussian. Consequently the actual reduced pair density rho_ac=Tr_(other two)|I><I| obeys

    Tr[(I-P_good) rho_ac] <= C exp(-cJ),

absorbing the polynomial normalization. It is SU2-invariant and block diagonal in the actual pair Casimir decomposition. This holds for every pair of incident source legs, not only a selected special root pairing.

## 2. A genuine interior total-spin pair density excludes simultaneous magnetic poles

Fix ANY common compact quantization axis z. For each of the two physical spin irreps, call a magnetic state polar if j-|m|<=delta J for a sufficiently small fixed delta>0. Both signs of m are included. We show for every pair of such polar eigenvectors

    <j_a,m_a; j_c,m_c | P_good | j_a,m_a; j_c,m_c>
       <= C exp(-cJ).                                       (4)

If their dominant signs agree, their common total magnetic absolute value is at least j_a+j_c-2 delta J. Take delta<c0/8. This is strictly above the maximum total spin in P_good, so the projection in (4) is EXACTLY zero. This uses the actual total magnetic conservation alone.

If their dominant signs are opposite, their magnetic eigenvectors need not be coherent (their small polar deficits can be order J). Use the exact Dicke-state realization of a compact spin-j magnetic eigenvector in the true symmetric spin-half tensor power. With polar deficit ell=j-|m|, it is the equal-norm signed (by phase convention, equal up to fixed phases) superposition of binom(2j,ell) normalized orthogonal product states with ell flips from its dominant pole. Thus their tensor product polar pair is a sum of at most

    N_flip = binom(2j_a,ell_a) binom(2j_c,ell_c)
            <= exp(C J eta(delta))

ordinary product vectors, each with absolute coefficient 1/sqrt(N_flip). Here eta(delta) tends to zero as delta tends to zero by the standard binomial entropy count, uniformly when j_a,j_c are between fixed macro multiples of J. The spin-half tensor representation embeds the two exact spin irreps isometrically; projection onto a total magnetic spectral event can equally be computed in the larger ordinary tensor product, since the symmetric representation is invariant.

In EVERY such product vector the measurement of M_u along ANY unit axis is a sum of independent bounded spin-half outcomes. Its mean is (m_a+m_c) z dot u, because all these product terms have the same numbers of flipped spins in each group. In particular that mean is at most |j_a-j_c|+2 delta J even with opposite dominant signs. For every s in P_good this lies at least a fixed cJ below s if delta is small. Applying Hoeffding gives Prob_product(M_u>=s)<=exp(-c1 J) uniformly in u,s and all the flip choices. For the normalized Dicke superposition, Cauchy-Schwarz of the projected component vectors gives

    ||P_(M_u>=s) v_Dicke||²
       <= N_flip max_product ||P_(M_u>=s) v_product||²
       <= exp((C eta(delta)-c1)J).

Choose delta once small enough that C eta(delta)<c1/2. The gap c1 can be chosen uniform for all smaller delta in view of (2). Inserting this bound in the genuine compact resolution (3) and summing over the O(J) total spin s in P_good proves (4), with a positive exponential margin. There is no stochastic independence assumption for the Dicke state itself: the independence is used only on its exact product terms and the superposition penalty is explicitly bounded.

Since rho_ac commutes with the actual total-spin projection, its bad component has the exponentially small trace established in section 1, while its good component is <=P_good in positive operator order (rho_ac is a density). For every double-polar pair basis vector, its diagonal expectation of rho_ac is thus bounded by (4) plus the bad trace. There are at most O(J²) such magnetic pair basis vectors. Summing shows

    Prob_(rho_ac)(both legs polar along any common axis)
         <= C exp(-cJ).                                     (5)

This is an exact source-shape consequence of the actual ordinary LS coherent preparation. It does not assume independent magnetic variables after projection, or that the regular geometric quantum tag is a single classical point in a pair basis.

## 3. True common Cartan relative boost yields a Gaussian noncompact overlap envelope

At a genuine nonroot fixed source site in the integrated all-tag K5 matching estimate, its two rim carriers experience the SAME actual normal pair x,y. Their minimal-K compressions T_a(x,y),T_c(x,y) have the common Cartan decomposition of the actual relative SL2(C) frame; each is a left/right compact rotation in that representation times the genuine diagonal magnetic compression t_m(r), r=d(x,y). The left and right compact rotations are joint SU2 rotations on the pair. The invariant density rho_ac commutes with both such joint rotations. Actual epsilon dualizations of the oriented legs amount to the usual compact-equivalent representation with a magnetic sign reversal or conjugation, which does not change either singular value or the polar deficit j-|m|. This is important: two independent arbitrarily chosen Cartan axes would not justify (5), but the actual integrated site has one physical relative frame for all its legs.

The preceding exact physical two-pole Cartan estimate (e.g. all-rapidity-geodesic-middle-tube.md and saturated-cap-bivectors-force-logarithmic-escape.md) gives

    |t_m(r)| <= q(r)^(j-m+1)+q(r)^(j+m+1),
    q(r) = 1/(2 cosh(r/2)-1),

as well as the real uniform op norm bound C phi(r), phi=r/sinh r. Since -log q(r)>=c min(r²,1), a nonpolar magnetic index j-|m|>=delta J has |t_m|<=2 exp(-c J min(r²,1)). On the pair diagonal abs product, when at least one leg is nonpolar the product of the two absolute coefficients is bounded both by C phi(r)² and by C phi(r) exp(-cJ min(r²,1)). Taking the geometric mean of those two bounds yields C phi(r)^(3/2) exp(-c'J min(r²,1)). On the double-polar event use C phi(r)² and the exponentially small actual rho_ac probability (5).

Write M=T_a(x,y) tensor T_c(x,y). This product may not itself be positive or its factors may have nontrivial phases. The exact Schmidt matrix R_I of the source invariant across this pair and its complementary pair satisfies R_I R_I†=rho_ac. For any bounded complementary factor N (the actual matching and root-spoke transfers), the spinor/Tensor trace pairing is bounded by

    |<I,(M tensor N) I>| <= ||N||op ||R_I† M R_I||_1.

Use the polar factorization M=|M†|^(1/2) U |M|^(1/2) with contraction U. Schatten Cauchy gives

    ||R_I† M R_I||_1 <=
       sqrt(Tr[rho_ac |M†|] Tr[rho_ac |M|]).

Each of the two absolute-operator traces is the SAME magnetic product expectation of the actual |t_{m_a}(r) t_{m_c}(r)| under the diagonal of rho_ac in the common Cartan axis, by joint SU2 invariance and the actual Cartan left/right rotations. Thus the preceding estimates using (5) give

    ||R_I† M R_I||_1
       <= C phi(r)^(3/2) exp[-c J min(r²,1)].

The other actual principal-series leg of the site contributes at most C phi(r) in op norm and the remaining normalized root-spoke W(x)†W(y) is uniformly bounded exactly as in the previously established site estimate. We obtain the actual TWO-SITE-POINT overlap envelope

    |< I, actual four factors at x,y I >|
         <= C phi(r)^(5/2) exp[-c J min(r²,1)].              (6)

All orientation duals are the original ones; no positivity of an unaveraged kernel has been introduced. This uses the physical magnetic distribution of the actual prepared invariant to get a real overlap bound between the true noncompact normal points rather than a guessed Gaussian integrand.

It is globally integrable with uniform radial L1 norm O(J^-3/2): for r<=1, sinh²r ~r² and phi<=1, so integrate r² exp(-cJr²) to get the actual three-dimensional Gaussian scale. For r>=1, the exponential exp(-cJ) remains and phi(r)^(5/2) is integrable against the genuine sinh²r hyperbolic volume because its large-distance exponential rate 5/2>2. This treats all actual relative distances, including near coincidence and escaping hyperbolic normal configurations. It improves the prior pair trace-norm envelope, for which the r^-4 singularity cost part of the power at r~J^-1/4.

In the true site integrated norm calculation set f(x)=phi(x) times the ordinary proof's logarithmic-ball indicator. Its actual L² norm squared is O((1+R0)^3). By radial Schur on H³, the envelope (6) gives for the normalized fixed source site tensor

    || B_source / sqrt(d_u) ||HS² <= C (1+R0)^3 J^-3/2,
    || B_source / sqrt(d_u) ||HS <= C (1+R0)^(3/2) J^-3/4.  (7)

The original general site bound was J^-1/2 for macro rim legs; (7) gains an actual J^-1/4. This is the bound for the true prepared source site, not for arbitrary tag choices. It keeps the other site's all-tag operator rank estimate and the genuine side frontier. The same previously uniform 10-link star tail restores the entire ordinary vertex beyond that auxiliary proof ball, by fixing its constant large enough for the bounded new polynomial exponent; no integration domain is changed in the result.

## 4. Complete source output operator, with the sharpened HS role at every nonroot source matching

Use the same actual 2|3 all-tag root matching and true DAG contraction as coherent-site-pressure.md. If the fixed actual source cap A is root, its true root matrix norm <=C J^-3/4 from the preceding direct pair reduced-density bound is unchanged. Otherwise let that fixed source take the HS role in whichever genuine matching pair contains it; (7) supplies a stronger actual local negative exponent by H/4 for that choice, while its partner uses the existing direct-sum operator norm for arbitrary physical tag entanglement. The other matching pair and the root-tag orthogonality argument remain unchanged. This uses the same source preparation and side frontier as before; it controls ALL cap output and every genuine internal tag entanglement. At no step is the source approximated by independently chosen magnetic components, and no outgoing measure/test is imposed.

Accordingly in the true 51-coordinate source ledger with radial/cross-difference counts of radial-cross-shell-pressure.md add H/4 to B for every root choice not equal to source A, and retain the exact prior root gains for that choice. At root A the physical coherent flattening gain 3H/4 is used as before. The source conditions m_i=H+O(1), g_m=0 and all genuine outgoing/radial shell/difference constraints and side-rank costs are unchanged. Three exact Farkas certificates, one per radial-order representative, now give simply

    G-C >= 31H/24

without ANY extra actual output-spin comparison branch. All 51 coefficients of each certificate check exactly. Thus summing on the 24 original physical cells gives 31H. The independent old unflagged all-log coercive tail (we may use the new radial-cross bound too) holds for this fixed source as before. Blend a sufficiently small fixed epsilon weight, then perform the whole unbounded radial and outgoing spin-shell sum with every actual side tags retained. This proves (1) for the ORIGINAL complete output norm.

With the true pressure rho_h and whole normalized S=T_h/rho_h, the actual fixed-source principal projection and arbitrary depth response satisfy

    ||S^k X|| <= C_epsilon J^(-31+epsilon) polylog / rho_h
        for every k>=1,
    ||1_(|S|>=q) X||² <= C_epsilon q^-2 J^(-62+2epsilon) polylog² / rho_h².

This sharper complete bound still does not fix the true rho_h relative to the actual matched lower J^-48. Its genuine conditional implication is that substantial normalized response or a fixed positive principal occupation of such regular coherent source states forces actual source-free rho_h to decay at least at the J^-31 absolute scale up to the indicated losses. It makes progress on the fixed-sector main physical pressure/geometry problem without claiming it is solved. The exact sharp causal cross amplitude and the global all-h common-normalization result remain unchanged.

## 5. Verification

polar-coherent-site-pressure-replay.py independently reconstructs the actual local inequalities and three exact unbranched 51-column Farkas certificates; no optimizer is imported in replay. The native PolarCoherentSitePressureRows and PolarCoherentSitePressureCertificate check packed signed coefficient arithmetic and the exact global exponent. The raw coherent probability estimates, true compact Casimir projectors, actual reduced pair density and common-axis Cartan overlap inequality, uniform real H³ Gaussian integrability and original whole tag/radial summation are the analytical arguments above. No high-cost numerical integration or new geometric variant is required. The new physical ingredient is the actual regular-source double-polar exclusion (both signs and all common axes), which genuinely improves noncompact site kernel control rather than merely rearranging old spin counts.
