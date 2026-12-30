[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical binary dephasing pressure and cyclic trace criteria for the actual source-free asymmetric Regge corner

We continue the ordinary source-free pointwise-mirror full 24-cell EPRL transfer and the actual genuine unequal-half macro Regge color block identified in actual-regge-offdiagonal-principal-routing.md. This is an exact way of reducing ITS positive principal occupation to the response of three genuine binary geometric dephasings, without assuming the principal state is simple, faithful, or diagonal. Unlike the earlier artificial radial-zero weighting, the diagnostic maps here are completely positive themselves and retain the full original half amplitudes. At unit strength the derivative tests are exactly single physically defined insertions in the complete original cyclic trace. We also prove that such a binary dephasing has a strict, quantitatively significant effect on the actual two-band prepared bivalent return, using the truly unmeasured inter-half coherence proved in complementary-interior-star-coherence.md. The macro principal occupation itself is not evaluated; a gap-free finite-depth probe and an exact spectral criterion are given, not a claim that a one-step effect implies a principal effect.

## 1. Binary actual half-color comparison and the positive dephased pressure

Fix a true reflection-symmetric h with positive full norm rho, in particular the actual matched growing-h curved Regge family at ordinary finite gamma. Use the complete true Hilbert-Schmidt vectorization H=direct_sum_s S_2(H_s) of the pointwise mirror. Write Phi=F T_h F for the genuinely CP compact self-adjoint full transfer, with all original shared data and internally coherent half amplitudes, and positive edge rho=||Phi||. Let E be the actual finite-rank positive-principal projection at eigenvalue rho.

Choose any genuine collection A of half-color configurations, with the actual seam block specified as necessary, and P_A the corresponding half-space orthogonal projection in the direct-product block algebra (retains ALL tags of the selected half colors). Set
    D_A(X)=P_A X P_A +(I-P_A) X (I-P_A),
    Q_A=I_H-D_A.
The first operator is just a binary color comparison: retain the full cap ket if its two reflected halves both belong to A or both belong to its complement, reject only the mismatches. This is a place where the actual pointwise mirror identification matters: in the ordinary cap counting basis D_A is a genuine orthogonal projection, not a partial trace of a half. It is a completely positive map on the half algebra, and an orthogonal projection in the HS norm. Q_A is the orthogonal mismatched-color projector; it is not itself asserted CP.

For 0<=t<=1 define the real physical source
    C_A(t)=D_A+t Q_A=(1-t) D_A+t I_H
and the source-weighted band
    Phi_A(t)= C_A(t) Phi C_A(t).                         (1)
C_A(t) is CP as a convex combination of D_A and identity, self-adjoint and contractive in the HS norm. Therefore (1) is exactly a compact self-adjoint CP transfer, at each fixed h, with positive spectral norm end rho_A(t) by the original absolute-value Rayleigh argument. Between repeated bands the source is C_A(t)^2=D_A+t^2 Q_A: just the actual optional binary comparison weighted by t^2 at that slice. All genuine radial and side labels and all other half colors and shape tags are still included, with their original physical weights. At t=1 the entire original completely unmeasured transfer is recovered exactly. We introduce no individual internal radial Kraus index. The original phase F is scalar on each seam and commutes with D_A and C_A, so all formulas also hold in the UNREPHASED ordinary T_h after conjugation.

The pressure rho_A(t) is nondecreasing with t and <=rho. Indeed if 0<=u<=t, t>0, then C_A(u)=C_A(u/t) C_A(t), so Phi_A(u) is a contraction congruence of Phi_A(t). It is also >= the matched bivalent one-band diagonal D_h>0 on the actual family, since the matched bivalent ket x0 is a definite half color, hence D_A x0=x0 for any such binary color set.

There is an exact strictness criterion:
    rho_A(t)=rho for one (and hence every) 0<=t<1
        iff ran E contains a nonzero vector x with Q_A x=0.        (2)
For the forward implication, compact CP ensures an attaining normalized positive-end Rayleigh vector x of Phi_A(t). Then
    rho = <C_A(t)x,Phi C_A(t)x> <=rho ||C_A(t)x||^2
        =rho[1-(1-t^2)||Q_A x||^2] <=rho.
At strict t<1 equality forces Q_A x=0 (so C_A(t)x=x) and x is in the original +rho eigenspace. Conversely such an x attains rho for every t by (1). This includes possible negative peripheral modes of the full transfer, and requires neither absence of other near-top states nor a positive Hilbert-space spectrum. For a simple principal direction, (2) says that no pressure gain from unmeasured mismatched colors occurs exactly if this direction is fixed by the binary comparison. For a degenerate E, merely having SOME diagonal principal direction suffices for unchanged pressure and must not be confused with absence of all other coherent principal components.

## 2. A finite-strength comparison quantifying original principal mismatch

For fixed physical h let delta>0 be the gap between rho and the upper end of Phi on E^perp. It exists by compactness at this h; no uniform delta in large J is claimed. Put
    p_min = min_(x in ran E, ||x||=1) ||Q_A x||^2.
This minimum is attained in the actual finite-rank E. Let t<1, epsilon=1-t, and for any unit test x put u=||Q_A x||, v=||(I-E) C_A(t)x||. The true quadratic-form pressure loss is at least
    rho - <x,Phi_A(t)x> >= rho(1-t^2) u^2 + delta v^2.     (3)
This follows by applying the gap estimate to C_A(t)x and using its exact orthogonal kept/removed norm splitting.

Write alpha=sqrt(p_min)<=1 and w=||(I-E)x||. Since ||E x||>=1-w, the definition of p_min gives
    alpha(1-w) <= ||Q_A E x|| <= u+w.
Also w<=v+epsilon u, by the triangle inequality and C_A(t)x=x-epsilon Q_A x. Thus alpha<=3u+2v, a deliberately simple uniform coefficient choice valid for 0<=t<=1. Let A0=rho(1-t^2)>0. The exact cleared weighted Cauchy identity
    (9 delta+4 A0)(A0 u^2+delta v^2)-A0 delta(3u+2v)^2
       = (2 A0 u-3 delta v)^2
and (3) imply
    rho-rho_A(t) >= [A0 delta/(9 delta+4 A0)] p_min.       (4)
This holds at every finite t<1, not only in infinitesimal perturbation. Conversely choose a minimizing principal unit e; expanding C_A(t)e=e-epsilon Q_A e and using Phi e=rho e,
    <e,Phi_A(t)e> >=rho-rho(2epsilon+epsilon^2) p_min
because ||Phi||=rho. Thus
    rho-rho_A(t) <=rho(2epsilon+epsilon^2) p_min.           (5)
Equations (4)-(5) are genuine bounds on the original spectral mismatch using a physical dephasing pressure, with no unknown offdiagonal history cancellation replaced by an inequality. They only constrain the MIN principal mismatch in a degenerate positive cluster. The derivative of the positive edge for epsilon->0 is similarly 2rho p_min (isolation of the original finite principal cluster and elementary quadratic completion). We instead next use a total-cluster derivative that recovers the desired corner for ANY degeneracy.

## 3. Recover the original full principal trace in a specified asymmetric Regge block from three binary responses

Let d=rank E. For sufficiently small epsilon>=0, write Lambda_A(1-epsilon) for the SUM of the largest d positive eigenvalues of Phi_A(1-epsilon), which by norm perturbation remain isolated as a positive d-dimensional cluster. Exactly
    Phi_A(1-epsilon)=Phi+epsilon V+epsilon^2 W,
    V=-(Q_A Phi+Phi Q_A),  W=Q_A Phi Q_A.
The one-sided cluster derivative is
    d_A := lim_(epsilon->0+) [d rho-Lambda_A(1-epsilon)]/epsilon
        = 2 rho Tr(E Q_A).                               (6)
Here Tr is the actual Hilbert-space trace, not a half-Algebra normalized trace.

For completeness the finite-cluster perturbation can be proved directly by the Ky Fan variational principle rather than differentiating individual possibly crossing eigenvalues. For any rank-d orthogonal projector P' on H, let l=Tr((I-E)P')∈[0,d]. The original gap implies Tr(P' Phi)<=d rho-delta l. Also
    ||P'-E||_2^2=2l,    rank(P'-E)<=2d,
so ||P'-E||_1<=2 sqrt(d l). Supremizing the perturbed trace gives
    Lambda_A(1-epsilon)
      <=d rho +epsilon Tr(E V)
        + sup_(l>=0)[-delta l+2epsilon||V|| sqrt(d l)]
        +epsilon^2 d ||W||.
The supremum is at most epsilon^2 d ||V||^2/delta by a square completion. Testing P'=E gives lower bound d rho+epsilon Tr(E V)-epsilon^2 d||W||. Therefore the expansion d rho+epsilon Tr(E V)+O(epsilon^2) is valid at the fixed h including degeneracies. Since Phi E=E Phi=rho E, cyclic trace on finite-rank products gives Tr(E V)=-2rho Tr(E Q_A), proving (6).

Now choose A={a} and B={b}, the two DISTINCT actual half-color patterns at the SAME seam of one of our original real macro Regge caps (their precise asymmetry already verified, e.g. the squared physical area gap 101/420). Write P_ab(X)=P_A X P_B as a genuine orthogonal HS projection; similarly P_ba. The original full physical spin block m=(a,b) is exactly P_ab. In the full HS elementary matrix decomposition the binary mismatch masks obey the exact identity
    Q_A+Q_B-Q_(A union B)=2(P_ab+P_ba).                   (7)
It only requires A,B disjoint; all other half colors remain in the complement. For example an A-to-B matrix coefficient is mismatched across both individual cuts but not across their union; it occurs twice. A-to-outside and B-to-outside coefficients cancel. This is an identity of actual physical label projections, not a conjectured symmetry of the spin amplitudes.

The antiunitary HS adjoint X->X^dagger commutes with Phi and E because the actual full channel preserves Hermiticity and is self-adjoint. It exchanges P_ab and P_ba, so their real nonnegative trace weights Tr(E P_ab),Tr(E P_ba) agree. Using (6)-(7),
    d_A+d_B-d_(A union B) = 8 rho Tr(E P_ab).             (8)
All three derivatives are genuine binary dephasing cluster responses of the same original T_h. No independent local radial summand is used. In particular the fully specified actual original macro block is occupied by the principal eigenspace iff the left side of (8) is strictly positive.

To relate to earlier definitions, eta_m=||P_ab E||^2=||E P_ab E||, and the nonnegative trace in (8) satisfies eta_m<=Tr(E P_ab)<=d eta_m. Its vanishing is exactly eta_m=0. With unique normalized positive Perron Y, d=1 and the trace equals ||P_A Y_s P_B||_2^2, the actual asymmetric color occupation. For a degenerate E the cluster sum (6) rather than the ordinary maximal edge is essential: an individual pressure plateau does not establish all other coherent top components vanish. We therefore have a direct test for the specified hard macro corner regardless of whether we ever succeed in proving irreducibility.

## 4. A direct full unmeasured cyclic-trace insertion version, requiring NO spectral-gap fit

There is a useful equivalent route that does not require estimating any perturbed eigenvalues or resolving a nearly degenerate cluster numerically. At each fixed h the full true transfer belongs to Schatten S_p for p>36 by the previously established physical hyperbolic-cross aggregate regulator. Thus at every integer m>36 its ordinary cyclic m-band trace is the genuine full spin/side cutoff limit, with the genuine order of integrated contractions. This applies to our fixed h, not only to an externally minimized norm. Bounded C_A(t) preserves the relevant Schatten classes, and the original trace-class products for integer m remain well-defined with the physical dephasing factors.

Denote Z_(A,m)(t)=Tr(Phi_A(t)^m). The original compact-operator trace is differentiable at t=1 from the left (indeed the polynomial product has a trace-class derivative). For rigor the congruence is differentiable in S_m norm by its explicit finite-degree expansion, and product differentiation in trace norm follows from Schatten Holder with m factors in S_m. The cyclic trace identity gives, without Q_A commuting with Phi,
    d/dt Z_(A,m)(1)
       = m Tr[Phi^(m-1)(Q_A Phi+Phi Q_A)]
       = 2m Tr[Q_A Phi^m].                               (9)
Each of the m physical insertions is cyclically equivalent and each congruence has TWO equal left/right contributions. Therefore this derivative can equally be evaluated directly in the FULL original ordinary cyclic trace as its trace with a single mismatched-color marker. It is not derived by replacing the unmeasured dynamics with iterated projected propagators. Equivalently Tr(Q_A Phi^m)=Tr(Phi^m)-Tr(D_A Phi^m), so it is the difference of the unconditioned trace and the trace with ONE actual binary comparison at one slice. The phase F does not alter these physical traces.

Let k be an even integer >36 and use the true normalization rho. Define the exact dimensionless insertion diagnostic
    R_A(k) = (1/2) [
      Z'_(A,k)(1)/(2k rho^k) + Z'_(A,k+1)(1)/(2(k+1) rho^(k+1)) ]
           = Tr[Q_A F_k],
    F_k=((Phi/rho)^k+(Phi/rho)^(k+1))/2 .
The ordinary spectral multipliers F_k are nonnegative for even k on [-1,1], equal one at +1 and zero at -1. Hence F_k>=E. At fixed h they converge in TRACE NORM to E, not merely operator norm: choose integer p>36 with summable |lambda|^p for eigenvalues of Phi/rho; for k>=p the multipliers are bounded by |lambda|^p, and every non-principal multiplier tends to zero including the negative peripheral one. Countable dominated convergence of their absolute differences proves the claim. Therefore
    Tr(E Q_A)=lim_(k even->infinity) R_A(k).
Using the exact physical mask identity and adjoint symmetry (also valid for F_k) gives the especially direct test
    Tr(E P_ab)= (1/4) lim_(k even->infinity)
                      [ R_A(k)+R_B(k)-R_(A union B)(k) ].  (10)
For each finite even k the bracket is already 4 Tr(P_ab F_k)>=4 Tr(P_ab E)>=0. It is an upper test that converges to the exact original source-free principal corner weight. Every term comes from genuine full cyclic band amplitudes, with a single physically specified comparison marker at unit source strength. Equation (10) removes any need to postulate a spectral gap of fixed size or to invert a singular Perron density. It does not provide a lower on the macro criterion from mere nonzero finite-k terms. The original established finite total-spin budget regulator gives the controlled cutoff order for each such trace just as before, and a binary bounded marker introduces no new trace divergence.

Thus (8) or (10) is an exact procedure to determine what the original macro occupation is, if the actual spectral/cyclic traces can be evaluated at the intended growing boundary labels. The needed trace information is still missing; we have not asserted a numerical sign for (8) away from the explicit prepared witness below.

## 5. An actual significant finite-depth dephasing defect from the proved source-free coherence

Take A to be the single actual star5-B half-color block from complementary-interior-star-coherence.md with fixed integer B>0. Its complementary star9-B block lies outside A. Their actual normalized real half shapes w5,w9 and the unique bivalent source x0 give
    mu = <w5 tensor conjugate(w9), Phi x0>
          >= c_(B,gamma) J^-48
for sufficiently large J at ordinary fixed finite gamma, after the entire actual shared/internal sum. The adjoint-opposite corner w9 tensor conjugate(w5) has the same absolute coefficient because Phi x0 is Hermitian. Both are actual orthogonal physical cap spin/shape unit vectors in ran Q_A. Hence
    ||Q_A Phi x0||_2^2 >= 2 mu^2 >= 2 c_(B,gamma)^2 J^-96.
We now compare TWO COMPLETE source-free bands to the same bands with an optional binary comparison precisely at their intervening slice. Let
    L_A(t)=<x0,Phi_A(t)^2 x0> .
Since C_A(t) x0=x0 and Phi_A(t) is self-adjoint, exactly
    L_A(t)=||C_A(t) Phi x0||_2^2
          =||D_A Phi x0||_2^2+t^2 ||Q_A Phi x0||_2^2.
Thus
    L_A(1)-L_A(t) >=2(1-t^2) c_(B,gamma)^2 J^-96.       (11)
At t=1 this is the ordinary complete two-band physical scalar with every intermediate color and shape unobserved. At t=0 only the binary matching comparison is inserted, not a radial filter or a full projection to any one geometry. Equation (11) is a strict difference of two actual, fully integrated, untruncated physical propagations, NOT an extrapolation of the one-band matrix element as the pressure.

The exact true matched one-band diagonal D_h=<x0,Phi x0> is comparable to J^-48 with strictly positive known analytic coefficient, established in matched-return-sharp-pressure-coefficient.md. Therefore their difference in THIS common physical calibration satisfies
    [L_A(1)-L_A(t)]/D_h^2 >= c'_(B,gamma) (1-t^2)>0
uniformly at large J for fixed t<1. This is a genuinely nonvanishing coherence-sensitive defect in a two-band propagation relative to the true reference one-band scale, sufficient to exclude replacing the input's unmeasured output by its half-color diagonal mixture even at that scale. It is different from merely proving two physical outgoing area sectors have positive probabilities: the removed component is an explicitly nonzero off-diagonal color-coherence amplitude generated by the COMPLETE source-free T.

When dividing by rho_h^2 instead of D_h^2, the lower is c (J^-48/rho_h)^2, which may vanish as J grows because the full pressure upper is not known at this scale. Equation (11) also does not force rho_A(0)<rho: a different principal mode might already be entirely diagonal. The exact tests (2),(8),(10) show precisely which further true physical information would be necessary to infer a source-free PRINCIPAL coherence, rather than confusing a finite-depth prepared effect with it.

Verification: BinaryDephasingPrincipalProbe.lean is checked against the native stock Lean 4.37.1 project Gram dependencies (no sorry/custom axioms). It proves exact arbitrary binary matrix mask inclusion-exclusion, symmetric weighted trace recovery of the ordered asymmetric block, exact two-band kept/removed norm splitting and coherence deficit, saturation criterion and cleared finite-strength weighted quadratic pressure bound, true finite associative matrix multiplication and cyclic trace, and arbitrary cyclic-position double insertion reduction. The actual Hilbert compact CP and cluster calculus, trace-class passage and the explicit full-star nonzero kernel input are analytic results provided here and in the named previous actual proofs. This packet does not claim a full numerical evaluation of the original Perron spectrum or infer macro occupation from the finite-depth star witness.
