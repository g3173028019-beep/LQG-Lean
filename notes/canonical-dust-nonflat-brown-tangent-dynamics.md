[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Unmodified original Brown physical dynamics on the full nonflat vacuum fluctuation Hilbert

The original nonflat common-zero stratum, its second-class constraint pairs and master threshold were constructed in canonical-dust-extensive-nonlinear-dirac-tangent.md and canonical-dust-nonflat-dirac-master-tangent-threshold.md. The latter established the actual Gaussian clock evolution and its leakage out of the threshold representation. We now close the analogous domain and full actual evolution limit for the original Brown roots, retaining all signed terms and their noncommuting tangent operators. In particular no selfadjointness of the original nonlinear signed Brown primitive is assumed. The result is at fixed microscopic Planck and a fixed regular nonflat vacuum point, not a finite-volume normalizable point zero or a continuum first-class claim.

## 1. Genuine original local signed Brown tangent and positive roots

In the balanced fluctuation identification I_t of the preceding note, use the actual unweighted scalar and vector rows W=(C,D_a/2), including their true normalization. At the actual exact vacuum all their auxiliary principal constants vanish, so all original physical W and each fixed composition of their formal adjoints converge on dilated Schwartz tests to the genuine real linear Weyl quadratures ell_r at that point. Let

    Q_v = ell_(C,v)^2 - sum_(a=1)^3 ell_(D,a,v)^2.

The last three ell are the actual D/2 rows. This is the *signed* Brown tangent: it is not the absolute square sum or the Gaussian scalar. Every term is a Weyl-ordered quadratic because it is the square of a real linear form. The finite-dimensional Schrödinger representation is in the actual regular Gauss fluctuation chart of d=6N_v canonical pairs.

Let B_v be the minimal closure of the original symmetric signed Brown primitive on true finite-spin tests, and S_v=B_v*B_v the genuine nonnegative selfadjoint operator. The physical local root is S_v^(1/4), exactly as in the earlier full original root construction, with NO choice of a selfadjoint signed B_v extension. The genuine complete original products on finite tests and balanced scaling give, for every Schwartz f,

    || S_v I_t f - I_t Q_v^2 f || -> 0.

All four original scalar/vector factors in every term of this product are retained. The previously established regular AL localized calculus with true exact finite spin tests applies since the actual reference point has strict nonzero volume at every site. In particular the comparison is at fixed physical Planck with auxiliary t only defining the dilated states. This remains true on the full 12N_v-dimensional linearized symplectic space; replacing by mutually commuting geometric modes is not used.

Every real quadratic Weyl operator Q_v is essentially selfadjoint on Schwartz. To see the requisite elementary Nelson estimate, take the positive harmonic comparison N=1+sum_j(q_j^2+p_j^2). Creation/annihilation operators show that each quadratic has operator norm bound C||N f|| on Schwartz. Its commutator with N is again a finite quadratic polynomial with form controlled by C<f,N f>, by Cauchy-Schwarz on first-order q_j,p_j. N is selfadjoint with Schwartz core; the standard Nelson commutator theorem (the same general criterion previously used from 1805.08644 App.C) therefore applies. Use the resulting selfadjoint Q_v.

Schwartz is also a GRAPH core for Q_v^2. The one-parameter unitary of a real Weyl quadratic is the metaplectic lift of its linear real symplectic Hamiltonian flow (with the ordinary scalar phase if a constant is present). It preserves Schwartz continuously in its seminorms on compact time intervals. For any psi in Dom Q_v^2, a smooth compact-time approximate identity convolution of e^(isQ_v)psi approximates psi in the graph norm, by spectral calculus or strong continuity also on Q_v^2 psi. At each fixed smooth compact convolution f(s), the convolution operator on arbitrary L^2 is bounded into Dom Q_v^2, since the two generator derivatives move to f''(s) by integration by parts. Approximate its input psi in norm by Schwartz; the convolutions of Schwartz inputs remain Schwartz by the stated seminorm continuity and compact integration interval. Combining these two approximations proves the graph core. The same argument applies to a real quadratic with additional real linear terms: its unitary is an affine metaplectic action (Weyl translations times the quadratic lift), also Schwartz-preserving. No assertion that Schwartz vectors in general are analytic for Q_v^2 is needed.

The core resolvent calculation of the preceding note now compares S_v to Q_v^2. For the unbounded fourth root, first truncate it by a smooth compact spectral cutoff. The core comparison gives convergence for these bounded C_0 spectral functions. The actual norm ||S_v I_t f|| is uniformly bounded for Schwartz f by the true complete word comparison; for x>=R, x^(1/4)<=R^(-3/4)x. Thus the high-energy root tail is uniformly negligible as R->infinity, and so is the tangent tail. Consequently

    || S_v^(1/4) I_t f - I_t |Q_v|^(1/2) f || -> 0.

This compares the actual original nonnegative Brown root to the absolute value of the *quantized signed quadratic*, not to pointwise square root of its classical symbol, even where that symbol changes sign.

## 2. Essential selfadjointness of the noncommuting tangent positive root sum

On Schwartz define A_B = sum_v |Q_v|^(1/2). All terms are positive and contain Schwartz in their domain. The fact that each root individually is selfadjoint is not by itself sufficient to claim an operator core for their sum. We prove that the genuine finite sum is essentially selfadjoint without a sign assumption on the Q_v or a supposed common diagonal basis.

Take the ordinary harmonic N above, whose number eigenspaces H_n are finite-dimensional, with N eigenvalue lambda_n=1+d+2n. Let R_L=chi(N/L), L->infinity, where chi is a real smooth compactly supported function on the real line, equal to 1 on a neighborhood of [0,1], with 0<=chi<=1. Each R_L is a true selfadjoint finite-rank operator with range in finite Hermite span, hence Schwartz; R_L -> I strongly. For any one Q_v, each of its quadratic monomials in creation/annihilation operators shifts the total number by at most two. Its block between H_n and H_(n+k) has norm <=C(1+n) for |k|<=2, by the elementary operator bounds a_j^* a_j <= n and a_j a_j^* <= n+1 on H_n and applying them sequentially. The same finite-band property holds if a real linear or constant term is added.

The corresponding block of [Q_v,R_L] is multiplied by chi(lambda_n/L)-chi(lambda_(n+k)/L). This is bounded by 4||chi'||_infty/L and is identically zero if both arguments lie in the constant-one region or both outside the support. All possible nonzero blocks have n=O(L), hence each resulting block is uniformly O(1). For each of the at most five shifts k the block shift norm is the supremum over disjoint H_n and H_(n+k); the finite sum is therefore uniformly bounded on the full Hilbert. The commutator actually vanishes on every fixed finite Hermite span for large L, giving strong convergence to zero by density. R_L preserves Dom Q_v because its range is finite Hermite, and the bounded closure just computed is the genuine commutator on this domain by the core.

Use the elementary spectral representation

    |Q_v|^(1/2) = c integral_0^infinity (I-cos(u Q_v)) u^(-3/2) du,

where the positive numerical c is determined by the scalar identity from substituting u|lambda| in the convergent integral; truncations converge strongly on Dom |Q_v|^(1/2) by the scalar spectral dominated bound. For the bounded cosine commutator the Duhamel identity for e^(iuQ_v) and R_L gives

    ||[cos(u Q_v),R_L]|| <= min(2, |u| ||[Q_v,R_L]||).

On Dom Q_v it follows by differentiating the unitary-product pairing and integrating, since R_L preserves the domain and [Q_v,R_L] is bounded; extension by density gives the operator identity. The same is true for negative u and hence cosine. The integral commutator bound is absolutely integrable uniformly in L: u^(-1/2) at zero, u^(-3/2) at infinity. For each fixed u the cosine commutator converges strongly to zero simply because R_L -> I strongly. Dominated convergence on each test vector therefore proves that [|Q_v|^(1/2),R_L] extends to uniformly bounded operators converging strongly to zero. More explicitly compute the truncated commutator integral on Dom |Q_v|^(1/2), with R_L f in that domain; the strong truncated root limit on both vectors identifies the norm-convergent bounded integral with the original commutator there. This avoids treating an unbounded absolute root integral as a globally norm-convergent operator.

Sum over the fixed finite vertices. On Schwartz A_B is positive symmetric; its commutators [A_B,R_L] likewise extend boundedly and strongly approach zero. Suppose psi belongs to a deficiency space of A_B, so A_B* psi = +/- i psi. Test against Schwartz and use R_L selfadjoint, its range in Schwartz, and the bounded skew-adjoint commutator just established to obtain the exact identity

    A_B R_L psi = R_L A_B* psi + [A_B,R_L] psi.

It first holds weakly against Schwartz and both sides are genuine L^2 vectors. The right side tends to +/- i psi and R_L psi -> psi. The closure of the symmetric operator would therefore contain psi with that nonreal eigenvalue. Its symmetry forces psi=0. Both deficiency spaces vanish. This proves A_B is essentially selfadjoint on Schwartz, and its unique closure agrees with the positive closed form sum of the true local tangent roots (that form sum is an extension on Schwartz). In particular no ESA of the original nonlinear signed Brown primitive was used, and no commutation of different Q_v or roots is required.

## 3. Exact lifted Brown evolution at arbitrary fixed physical dust time

The original actual physical H_B is the closed positive form sum of the local S_v^(1/4). Every true original finite test lies in each root operator domain, and belongs to the represented global sum domain with its action equal to their sum (test against the common form domain). The comparison of section 1 hence gives

    || H_B I_t f - I_t A_B f || -> 0

on the full actual tangent Schwartz graph core. Core/resolvent comparison is consequently valid for this unmodified physical H_B and the true selfadjoint tangent A_B. For the full unitary at any fixed real proper time T, apply bounded C_0 intertwining to a smooth energy-cutoff version of exp(-i T E/hbar_0), then remove the cutoff: the high-energy spectral tail on I_t f for Schwartz f is <=R^-1||H_B I_t f|| uniformly, and the corresponding tangent bound holds. Uniform boundedness and density extend the unitary intertwining to every tangent Hilbert vector:

    || exp(-i T H_B/hbar_0) I_t f - I_t exp(-i T A_B/hbar_0) f || -> 0.

This is the unrestricted original physical Brown positive-root evolution starting with the actual regular finite-spin packets, without any intermediate projection or modified dynamics. It is at fixed finite graph, fixed physical Planck and fixed T; there is no simultaneous continuum/refinement claim. Together with the genuine Gaussian result, the two full original local fluctuation evolutions are now both determined even though the original nonlinear vacuum constraint bracket is nonzero and their tangent quadratures do not commute.

The two generators are genuinely distinct on this SAME exact vacuum tangent space. All 4N_v linear forms are independent, so there is a real symplectic tangent displacement z with every scalar ell_C(z)=0, one chosen vector row equal to 1 and the other vector rows zero. Let U_R be its genuine Weyl displacement by R z, normalized so U_R* ell_r U_R=ell_r+R ell_r(z). Then U_R commutes with the full tangent Gaussian generator, whereas the Brown signed quadratics in the displaced state satisfy

    U_R* Q_v U_R / R^2 = a_v I + O(R^-1) on every fixed Schwartz test,
    a_v=ell_(C,v)(z)^2 - sum_a ell_(D,a,v)(z)^2.

Here the residual is exactly an explicit linear Weyl polynomial divided by R and a quadratic divided by R^2, not an operator norm assertion on the whole space. Exactly one a_v=-1 and all others vanish. The scalar estimate |sqrt(|lambda|)-sqrt(|a|)|^2 <= |lambda-a| gives by genuine spectral calculus

    || (U_R* A_B U_R/R - 1) f || -> 0

for each such f: for each local root the squared error is at most ||(U_R*Q_v U_R/R^2-a_v) f|| ||f||. In contrast the Gaussian action on U_R f has the same norm as on f for every R. Thus A_B and A_G cannot agree even up to a constant multiple of the identity. This is not merely a classical absolute-radicand comparison; it is a statement about their actual quantum generators. R can be taken large but FIXED, then the genuine t->0 original complete evolution comparison applies for these Schwartz preparations at the same regular classical geometry. No limit with R depending on t is claimed.

## 4. The exact remaining threshold-retention criterion for the Brown dynamics

Use the true orthogonal constraint oscillator decomposition of the preceding master note. In these coordinates each ell is a real linear combination of oscillator q,p and commuting null coordinates x, with no residual y action. The actual Q_v is the direct integral of real oscillator quadratics Q_v(x), with coefficients polynomial in x. Each such fiber is selfadjoint with Schwartz core by the same Nelson/affine metaplectic argument; its positive root sum A_B(x) is essentially selfadjoint by the same finite harmonic-cutoff proof (constants may depend on x). At any fixed x0, Q_v(x)^2 -> Q_v(x0)^2 on Schwartz as x->x0, so core resolvent comparison and the bounded fourth-root tail argument give local root action continuity there. Summing on the Schwartz core gives A_B(x) strong resolvent continuity, and its unitaries strongly continuous in x by the same spectral cutoff argument. Thus the fiber fields are measurable. The full tangent operator is their direct integral tensored with the residual identity: each fiber sum is positive selfadjoint, and the direct-integral form realization extends the genuine full Schwartz operator, which is already essentially selfadjoint. There is no incorrect assertion that Q_v(x)-Q_v(0) is a bounded operator.

Let Psi_0 be the normalized product of the master oscillators' ground Gaussians, f_delta=Psi_0 times the normalized null squeeze g_delta(x)=delta^(-m/2)g(x/delta) and a fixed normalized residual Schwartz wavefunction (omit x if m=0). The actual tangent Brown evolution on these states approaches fiber evolution by A_B(0) on Psi_0 in the sense needed for the master probes: strong continuity of the unitary fiber on this fixed Psi_0 and dominated convergence after x=delta u make the norm difference from the constant fiber evolution tending to zero. For any bounded continuous master spectral effect b, the true tangent master fiber is M_osc+|x|^2, where M_osc=sum omega_a(q_a^2+p_a^2); its spectral b converges strongly at x=0 by the ordinary spectral theorem. Therefore the actual original ordered expectation is exactly

    lim_(delta->0) lim_(t->0) < U_B(T) psi_(t,delta),
                                  b(M_CD) U_B(T) psi_(t,delta) >
      = < exp(-i T A_B(0)/hbar_0) Psi_0,
                    b(M_osc) exp(-i T A_B(0)/hbar_0) Psi_0 >.

Here psi_(t,delta)=I_t f_delta normalized and U_B(T) is the genuine unmodified original Brown unitary. The t limit uses both already-proved actual operator comparisons; bounded continuous b beyond C_0 follows by scalar spectral tightness on the fixed limiting vector (or by approximation with cutoffs via the norm resolvent comparison). The delta limit above is separate, not a simultaneous t claim. In particular this formula concerns the actual master spectral readout of the actual physical dynamics, not a guessed oscillator measurement in the full original Hilbert.

The master oscillator ground is simple in the oscillator fiber. Retention at every T of the original threshold pairing's master-minimum sector in this ordered Brown experiment is therefore **equivalent** to Psi_0 being an eigenvector of the genuine selfadjoint A_B(0). It is in the latter's domain. If P_0 is its ground rank-one projection and ||(1-P_0) A_B(0) Psi_0||>0, the actual excited probability is positive at every sufficiently small nonzero T by the strong generator derivative, and the same fixed energy-gap spectral lower test as in the Gaussian proof measures this in the original theory. Unlike the Gaussian sum of absolute *linear* quadratures, Q_v may be indefinite and its absolute quadratic square root is not a simple coordinate cusp. We do NOT assert the nonzero coefficient for the actual general finite graph; cancellation among the noncommuting Brown roots has not been classified. The completed new result is the unrestricted Brown tangent evolution with its original full signed-root sum domain, genuine clock distinction, and exact ordered spectral criterion; it is neither a proof of Brown threshold leakage in all cases nor the construction of a full nonlinear positive-volume common zero.

Verification: the focused Lean leaf checks the signed quadratic displacement identity and the finite shift/support arithmetic. The analytic core, bounded fractional-commutator, full actual root/evolution comparison and direct-integral limit are the rigorous functional analysis above, not claimed entirely formal in Lean.

## 5. A strict gap of the sum of the two genuine physical clock energies on the complete nonflat tangent Hilbert

The positive master threshold alone does not imply a lower bound for the sum of the physical square-root clock energies: in an arbitrary form domain, small expectation of an absolute root need not bound the second powers of a signed word. Here we prove the actual two-clock tangent gap independently and directly in their **first positive energy forms**, by a central Weyl commutator of their actual generators. It is not a lower bound on the global original HLL spectrum, and its constant need not be uniform as the selected nonflat vacuum approaches the flat branch.

Let A_G=sum_v |ell_C,v| and A_B=sum_v |Q_v|^(1/2) be the two genuine selfadjoint tangent generators just compared to the original physical clocks. Write their positive form values g,h on a normalized psi in the intersection of their form domains. The actual signed scalar-vector bracket from the nonflat common-zero manifold guarantees at least one nonzero entry between some scalar and vector row in the real tangent CCR matrix Omega. We show that there is c>0, depending on this FIXED graph and point, such that

    g(psi)+h(psi) >= c

on the entire tangent form domain (including all oscillator excitations and all null/residual directions). The proof never needs psi to have finite second moments of the signed quadratures.

For a selfadjoint linear Weyl operator C and a selfadjoint signed quadratic Q, the elementary scalar spectral inequalities give

    || (exp(i a C)-I) psi ||^2 <= 2 |a| <psi, |C| psi>_form,
    || (exp(i b Q)-I) psi ||^2 <= 4 sqrt(|b|) <psi, |Q|^(1/2) psi>_form.

Indeed 2(1-cos u)<=2|u| and <=4 sqrt(|u|). They hold for the literal form moments by the ordinary spectral theorem, without strong generator domains. The square-root moment on the right of the second inequality is exactly the true Brown local positive energy form. Each respective form is bounded by its whole clock form.

First suppose two actual scalar forms C,C' have a nonzero real CCR [C,C']=i omega I. Their exact Weyl relation yields a central commutator of U=exp(i a C), U'=exp(i a' C') equal to exp(-i a a' omega) I. Choose positive a,a' with a a' |omega|=pi. For any unitary product, the norm difference from identity on psi is at most the sum of the individual norm differences by expanding the telescoping product (all preceding factors unitary), and inverse and forward differences have the same norm. In particular

    2 <= 2 ||(U-I)psi|| + 2 ||(U'-I)psi||.

The scalar inequalities above and elementary Cauchy-Schwarz imply

    g(psi) >= 1/[2(a+a')].

The two local scalar energies are terms of the actual Gaussian form, so no bound involving h was even needed in this first case.

It remains the case where ALL scalar-scalar CCR entries are zero. Select a genuine original scalar C=ell_(C,u) and vertex v for which some d_a=Omega_(C,u;D,a,v) is nonzero, using the actual nonflat first-bracket result. Set Q=Q_v=ell_(C,v)^2-sum_a ell_(D,a,v)^2. With [C,ell_(D,a,v)]=i d_a I and C commuting with ell_(C,v), the genuine commutator on Schwartz is

    [Q,C] = 2 i sum_a d_a ell_(D,a,v).

Use the true selfadjoint quadratic flow V_b=exp(i b Q), which conjugates every linear Weyl operator to another real linear Weyl operator by the ordinary metaplectic symplectic action. Therefore C(b)=V_b C V_b^-1 satisfies [C,C(b)]=i omega(b) I with omega a real differentiable function of b. Since C(0)=C and C'(0)=i[Q,C]=-2 sum_a d_a ell_(D,a,v),

    omega(0)=0,    omega'(0)=-2 sum_a d_a^2 < 0.

In particular choose a sufficiently small fixed b≠0 with omega(b)≠0. This uses exactly the true signed Brown quadratic, including the MINUS sign of its three original vector squares. No formal exponentiation of unbounded products is required: the real linear symplectic quadratic flow is exact, and differentiation at zero is its finite linear matrix generator. Choose a>0 with a^2 |omega(b)|=pi, set U=exp(i a C), V=V_b and W=V U V^-1=exp(i a C(b)). Their exact Weyl central commutator U W U^-1 W^-1 is -I. Again telescope, now also bounding W by its three-factor expression, to get

    2 <= 2 ||(U-I)psi|| + 2 ||(W-I)psi||
      <= 4 ||(U-I)psi|| + 4 ||(V-I)psi||
      <= 4 sqrt(2 a g(psi)) + 4 sqrt(4 sqrt(|b|) h(psi)).

Cauchy-Schwarz gives the positive lower gap

    g(psi)+h(psi) >= 1 / [4 (2a + 4 sqrt(|b|))].

This proves the promised gap in BOTH possibilities for the actual scalar-scalar brackets, without guessing which holds at the particular true nonflat point. Crucially these conjugations use signed Q, but the smallness estimate uses exactly the physical absolute root, which restores the statement for the actual positive Brown clock rather than a signed replacement.

To connect this to a genuine original spectral observation, let M_clock be the positive closed form sum H_G+H_B of the two original clock energy forms on the full finite graph. This is an aggregate energy measurement (no substitution for either physical time). Its sum domain contains all actual finite tests and its action there is the true operator sum. The corresponding tangent A_clock=A_G+A_B is essentially selfadjoint on Schwartz: each Gaussian term is also |ell_C^2|^(1/2), hence use exactly the harmonic finite-rank cutoff and fractional-commutator proof of section 2 on the combined finite list of quadratics ell_C^2 and Q_v. Its closure is the actual combined tangent positive form sum. The previous genuine local root action limits imply

    || M_clock I_t f - I_t A_clock f || -> 0

on this full Schwartz graph core. Thus bounded spectral-function intertwining again follows by core resolvents. The spectral lower bound just proved gives sigma(A_clock) contained in [c,infinity). For any E<c, choose a nonnegative compact continuous b equal to 1 on [0,E] and supported strictly below c. The actual original low aggregate spectral probability obeys

    || 1_[0,E](M_clock) I_t f ||^2
        <= <I_t f,b(M_clock) I_t f> -> <f,b(A_clock) f>=0.

This holds for every fixed tangent Hilbert vector f via the bounded comparison, not just a particular coherent vector, with normalization for a nonzero f if desired. In particular fixed Schwartz preparations have original aggregate expectation tending to their positive tangent energy by the stronger action comparison. No assertion of a GLOBAL c-gap of the original M_clock is being made; the original near-flat/degenerate families are outside this fixed nonflat fluctuation scaling. Nor is it a uniform estimate for tangent f_t escaping with t. It gives a direct actual two-clock physical energy obstruction at the fluctuation scale around an exact regular nonflat classical original vacuum, even without using the unweighted master or assuming that a clock zero is automatically in all signed-square domains. This is stronger than just the positive M_CD tangent threshold for controlling the first physical energy forms. The gap c may shrink as the actual finite-regulator bracket tends to zero, and does not rule out continuum closure.

Verification: the focused Lean leaf also checks the elementary real quadratic gap arithmetic once the telescope and spectral-form bounds have been established, with the exact signed double-commutator coefficient. The true Weyl/metaplectic central relation, form estimates and actual aggregate spectral comparison are the analytical arguments above.
