[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp local physical Gaussian energy power at the original regular homogeneous flat geometry: t^(1/6)

This upgrades the actual regular homogeneous-flat kernel exclusion from its earlier vanishing t^(7/2) first-energy estimate to a **sharp power** t^(1/6), matched by the already constructed actual same-space low-clock squeezed states. The lower bound is on the unrestricted original first Gaussian energy form, for arbitrary normalizable mixed-parity states with fixed nonzero regular flat microlocal probability. No second moments, finite spin support, fixed tangent fluctuation preparation, or strong signed constraint product domain are required. This is the original finite-regulator physical energy at fixed Planck; t labels high-spin geometry, not a changed physical Planck. The regular high-spin physical volume grows as t^(-3/2) in the matching states. Neither a global gap nor a finite-volume common-kernel classification is asserted.

## 1. Actual nonzero third-order bracket and actual Gaussian comparison unitary

Fix original cubic periodic graph n≥8, Λ=0, β>0, microscopic action hbar_0. At identity holonomies and any constant invertible homogeneous normalized coframe, the genuine original signed scalar/vector constraints vanish at the classical point. The genuine scalar nested-bracket result of canonical-dust-general-homogeneous-flat-kernel.md proves that a real constant/standing-lapse nested bracket is nonzero for every such coframe. Expanding the real smears as finite linear combinations, at least one individual actual triple of original scalar rows has nonzero classical nested bracket
    p(z_*)={c_1,{c_2,c_3}}(z_*) != 0
at that fixed point. Here each c_i is the actual classical normalized original signed scalar at its selected vertex, or equivalently the same finite real smears; allowing repeated vertices in the triple causes no difficulty. All actual total-K contributions are retained. This is not a first-bracket hypothesis, which would fail at these very flat points. A small compact cotangent collar about z_* and its compact Gauss orbit has strict regular volume margins and nonzero p. We work at one such point and fixed graph before taking t→0.

Use exactly the true doubled scalar selfadjoint probe of canonical-dust-nonflat-original-local-physical-energy-gap.md:
    L_i=[0 C_i*; C_i 0]
on the doubled true Gauss Hilbert, where C_i is the original closed signed scalar word at the selected vertex. We can take actual individual vertices as just explained. The actual physical Gaussian local positive root dominates |C_i| as a first form, by its original positive signed primitive graph inclusion and the operator-monotone fourth root. For Ψ=(ψ,0) and g(ψ)=q_HG(ψ), the exact spectral form estimate therefore gives
    || (exp(i a_i t^(-1/6) L_i)-I) Ψ ||^2
                   <= 2 |a_i| t^(-1/6) g(ψ)
for every original Gaussian first-form state. The parameters a_i are fixed real calibrated constants chosen below; inverse unitaries obey the same bound. Although the exponent now contains a growing physical comparison parameter, this is only an energy probe using the original C and C*, not a claim of uniform true dust-time propagation.

## 2. True localized comparison at the short auxiliary times t^(1/3)

As established in the preceding original nonflat unitary proof, at auxiliary t action the doubled genuine generator is t^(1/2) L_i. Its principal regular symbol is sigma_x c_i, with sigma_x the exchange of the two Hilbert copies; choose the real bounded smooth scalar substituted operator F_(i,t) with its compact symbol agreeing with the actual c_i in a larger regular gauge-saturated collar. The original complete nonsmooth local finite-word/smooth comparison, now only to O(t) in this collar, gives the doubled difference to sigma_x F_(i,t) with this order after right or left microlocal localization. Gauge averaging on the full regular link cotangent collars gives invariant smooth symbols; all genuine finite-spin tests and smooth comparison trajectories remain in the actual off-diagonal generator domains as in that earlier proof. No choice of actual scalar signed selfadjoint realization is inserted.

For the exact growing-parameter probes U_(i,t)=exp(i a_i t^(-1/6) L_i), compare to
    U'_(i,t)=exp(i a_i t^(-2/3) sigma_x F_(i,t)).
The auxiliary semiclassical time is a_i t^(1/3), tending to zero. Hence all the finitely many smooth forward/backward comparisons in the group word below stay inside a fixed larger regular collar for small t. True Duhamel with the actual selfadjoint doubled generator on the smooth comparison trajectories gives O(t^(1/3)) norm error after every right detector in the smaller collar: the actual auxiliary word error O(t) is divided by t^(2/3), and the polynomial global original spin loss is paid by arbitrary-order weighted microlocal tails of the comparison trajectories. Smooth comparison propagation is the usual finite/short-time order-zero pseudodifferential propagation, not an Egorov assertion about the original non-smooth positive clock itself. This is exactly the previous all-state local unitary argument with the now chosen shorter auxiliary times. The same holds for negative parameters. A finite product of these exact unitary probes and their inverses thus differs from its smooth substituted word by O(t^(1/3)) after right localization; using the inverse word and taking adjoints gives also the LEFT localized norm comparison needed for arbitrary original input.

## 3. Bounded nested group commutator: rigorous approximation at the first genuinely nonzero order

Let U,V,W denote U'_(1,t),U'_(2,t),U'_(3,t) after diagonalizing the constant sigma_x. On either of its two eigenspaces these are e^X,e^Y,e^Z for bounded skew-adjoint exponents
    X=+/- i a_1 t^(-2/3) F_(1,t),
    Y=+/- i a_2 t^(-2/3) F_(2,t),
    Z=+/- i a_3 t^(-2/3) F_(3,t),
with the SAME sign on that component. All three symbols are smooth globally bounded order-zero compact symbols with the actual local principals. In the scalar pseudodifferential calculus an r-fold nested commutator count (r generator occurrences) gains t^(r-1) before the displayed scaling. Thus actual operator norm orders are
    r=1: O(t^(-2/3)),
    r=2: O(t^(-1/3)),
    r=3: O(1),
    r=4: O(t^(1/3)),
for every such fixed nested word from X,Y,Z. These are full bounded-operator estimates from symbol composition; on the scalar branch there are no noncommuting internal matrices spoiling the commutator gains. Higher lower-order symbol terms only improve the indicated error. In particular the genuine double commutator [X,[Y,Z]] is skew-adjoint with principal +/- i a_1 a_2 a_3 p (up to a single conventional Poisson sign); expansion error is O(t). Reversing all signs reverses this third-order coefficient, rather than giving the same signed phase on the two components.

Let G=e^Y e^Z e^-Y e^-Z, and form the *outer* group commutator
    K'=e^X G e^-X G^-1.
The norm of the inner first commutator can grow like t^(-1/3); it is not legitimate to truncate its BCH expansion and claim an o(1) error. Instead compare the exact conjugation of X by G:
    G X G^-1 = e^adY e^adZ e^-adY e^-adZ X.
Each of these adjoint actions is a true unitary conjugation, so has norm one on bounded operators. Its Taylor formula through degree k is the finite conjugation-integral formula, with remainder <= ||ad_T^(k+1)(A)||/(k+1)! for skew-adjoint T and bounded A. Expand the four successive actions retaining every term with at most two applications of an ad to X. Precisely, for a term already containing l=0,1,2 adjoints, expand the next conjugation to degree 2-l on it; the error then has at least three adjoints, i.e. FOUR generator occurrences, whose norm is O(t^(1/3)). Carry such existing bounded errors through subsequent exact unitary conjugations without amplifying them. This yields a genuine bounded remainder O(t^(1/3)) in the complete group conjugation, despite the norms of X,Y,Z diverging.

The finite degree-two algebra of e^A e^B e^-A e^-B is I+[A,B] modulo degree≥3. For A=adY,B=adZ, the constant term gives X, all the degree-one terms cancel, and [adY,adZ]X=[[Y,Z],X] by the exact operator Jacobi identity. Therefore
    G X G^-1 = X + [[Y,Z],X] + O(t^(1/3)).
The added K0=[[Y,Z],X] is bounded O(1) and skew-adjoint, and [X,K0]=O(t^(1/3)) by the same genuine fourth-order commutator bound. Now
    K'=e^X exp(-G X G^-1)
       = e^X exp(-X-K0)+O(t^(1/3))
       = exp(-K0)+O(t^(1/3))
       = exp([X,[Y,Z]])+O(t^(1/3)).
Here the first error uses unitary Duhamel, and for the second the exact bounded skew-adjoint product estimate ||e^A e^B-e^(A+B)|| <= ||[A,B]||/2 follows by comparing the generator of e^(sA)e^(sB) to A+B on s∈[0,1], just as in the preceding nonflat group estimate. Apply it with A=X,B=-X-K0. Crucially no norm exp(||X||) is used. This proves the claimed outer product limit rigorously.

For any bounded smooth real symbol κ, the bounded functional exponential of i Op_t(κ) has principal e^(iκ), with norm error O(t) by the elementary differentiated-symbol Duhamel argument in the preceding note. Thus on the two doubled components the smooth word K' has principal e^(iκ) and e^(-iκ), respectively, where κ is the calibrated multiple a_1 a_2 a_3 p. Choose the positive fixed parameters so |κ(z_*)|=pi. BOTH principal phases are then -1 at the actual point, and |e^(+/- iκ)-1| has a fixed positive lower bound on a smaller compact regular collar. The true nested bracket is indispensable: if only its first-order vanishing at the flat geometry were retained, this conclusion would not follow.

## 4. True original all-state local first-energy estimate at the sharp power

Return to the actual original doubled probes, defining G_t=U_(2,t) U_(3,t) U_(2,t)^(-1) U_(3,t)^(-1) and K_t=U_(1,t) G_t U_(1,t)^(-1) G_t^(-1). These are true original unitary words, with actual closed scalar and adjoint domains via the doubled realizations; the intermediate actual vector ψ is never assumed in a strong signed product domain. For any smooth gauge-invariant compact phase detector A_t supported in the smaller collar, take the bounded smooth doubled parametrix P_t with principal A/(exp(+/- iκ)-1) in the diagonal sigma_x basis and smooth cutoff in a slightly larger margin collar. Transform back by the fixed unitary diagonalization. Its norm is uniformly bounded in t. Ordinary symbol multiplication and section 3 give P_t(K'_t-I)=A_t⊗I_2+O(t^(1/3)). Section 2 gives the required LEFT actual comparison P_t(K_t-K'_t)=O(t^(1/3)), since each matrix component is a regular collar operator. Hence
    A_t⊗I_2 = P_t(K_t-I)+O(t^(1/3))
on the entire actual doubled Gauss Hilbert.

For Ψ=(ψ,0) telescope the ten actual unitary factors (two outer scalar probes and two four-term inner group products). Every factor has the exact first-energy bound of section 1 on this SAME Ψ, since preceding factors have unit norm and no estimate on an intermediate energy is needed. It follows that
    ||(K_t-I) Ψ|| <= C t^(-1/12) sqrt(g(ψ)).
As a result, for every actual original normalized ψ in the Gaussian first-form domain, without any parity, moment or strong signed-word restriction,
    || A_t ψ || <= C_A t^(-1/12) sqrt(q_HG(ψ)) + C'_A t^(1/3) ||ψ||.
In particular for any family of normalized original ψ_t with liminf ||A_t ψ_t||² ≥ p>0, 
    liminf_(t->0) t^(-1/6) q_HG(ψ_t) >= p/C_A² > 0.
The same lower bound applies to the total first energy of both positive clocks, since the Brown clock is nonnegative. No statement about arbitrary low energy vectors supported away from the selected regular collar is made. Constants are at fixed graph and selected homogeneous shape, and may depend on both. Nonorthogonal nonsingular homogeneous triads were expressly included in the true nested-bracket derivation, so the same proof works at every shape of the earlier compact flat-moduli family. If uniformity on such a fixed compact subfamily is wanted, choose finitely many local collars and parameters covering it by continuity of the finite nested symbol; separate detectors on that cover give a fixed positive minimum of the corresponding constants. No uniform continuum-regulator limit is asserted.

The same exact left-parametrix argument yields the matching sharp power for the actual unweighted master first form without new operator estimates. If psi is in the true common closed scalar/vector column domain defining q_M_CD, then Ψ=(psi,0) is in each selected doubled L_i operator domain. The scalar spectral bound |exp(i u x)-1|<=|u x| now gives
    ||(U_(i,t)-I) Ψ|| <= |a_i| t^(-1/6) ||C_i psi||
                         <= C t^(-1/6) sqrt(q_M_CD(psi)).
Use this stronger-domain estimate in the very same ten-factor telescope and already established left bounded parametrix to obtain
    ||A_t psi|| <= C_M t^(-1/6) sqrt(q_M_CD(psi)) + C'_A t^(1/3)||psi||.
Consequently fixed nonzero limiting localization probability p implies liminf t^(-1/3) q_M_CD(psi_t) >= p/C_M². The original upper squeezed packets below have q_M_CD=O(t^(1/3)), so this unweighted true master power also matches. This is a separate conclusion for its actual first-form domain; it is not inferred from comparing a clock first moment to a signed second moment in an arbitrary Gaussian form state, and says nothing by itself about membership in the strict inverse-output-volume domain.

## 5. Matching actual upper states and a strict positive-energy window at this scale

The earlier six-flat-moduli construction canonical-dust-flat-metric-moduli-vacuum-representation.md uses the exact same homogeneous regular centers with actual fixed-Planck Gauss packets of momentum width t^(1/3), connection width t^(2/3). Their norms and first means of BOTH genuine original physical clocks are O(t^(1/6)) from the true complete signed-word estimates and their exact fourth-root spectral inequalities. The actual unweighted master expectation is O(t^(1/3)), and the normalized volume/flux indicators concentrate at the chosen regular geometry. Their pseudodifferential detector probability for a collar containing their actual phase center tends to one. Thus the new all-state local lower bound matches the power of those genuine upper preparations: their actual Gaussian first energy and actual sum of two clock means are Theta(t^(1/6)). This is sharp in power for regular flat localization, not an exact numerical leading coefficient or a global minimization of the original positive Hamiltonian.

There is also an actual strictly positive energy spectral window at this scale with uniformly positive probability. Let K denote the same genuine positive aggregate measurement of the two original clocks and the unweighted master (with the fixed positive conversion constants of that earlier note; or simply the sum of the two clocks). Its first moment on the actual unfiltered normalized packets is O(t^(1/6)). The exact lower-form estimate above implies on the actual spectral subspace 1_[0,epsilon t^(1/6)](K)
    || A_t 1_[0,epsilon t^(1/6)](K) || <= C sqrt(epsilon)+C' t^(1/3)
after absorbing the fixed Gaussian weight. Choose a selfadjoint detector A_t equal to identity microlocally at the center, so ||(I-A_t)ψ_t||->0. Taking adjoints and using this concentration gives the same small upper bound for the low-window probability norm on the actual prepared vector. Meanwhile the true aggregate high-window probability above L t^(1/6) is <=C/L by the first moment spectral inequality. Choose fixed sufficiently small epsilon>0 and sufficiently large L to retain, for example, at least 0.99 probability in the strictly positive band (epsilon t^(1/6), L t^(1/6)] for sufficiently small t. Its normalized actual spectral projection is in the common first-form domain, has total clock energy at most L times this scale (with fixed weights), and retains a fixed nonzero regular microlocal probability by its norm distance from the original prepared state. No common spectral projection of two noncommuting clocks is used. If asymptotic unit geometry probability rather than a fixed high probability is desired, the unfiltered squeezed packets already give that with the sharp first mean; one may also let the protective band constants widen slowly, but this is not needed for the fixed-power first-mean result. The construction does not assert exact strict inverse-volume output membership.

The actual high spins in these states carry physical volume of order t^(-3/2) at fixed microscopic action. Their t^(1/6) small physical mass is therefore compatible with the previously established original near-zero continuum of flat-moduli representations at diverging geometry, and the true exact-kernel exclusion at high-spin regular Minkowski localization. The new result is a sharp local physical energy scale caused by the actual first nonzero nested scalar bracket, not a statement that vacuum spacetime must have that mass at fixed physical volume, nor a replacement clock Hamiltonian.

Verification: Lean checks the genuine nested adjoint-map degree-two cancellation (including the Jacobi reduction at the algebraic level), the sign reversal between doubled scalar components, and the integer action-power bookkeeping. The analytic physical proof is the true original first-form order and localized unitary comparison, uniform bounded nested-conjugation estimates, actual microlocal parametrix and the already established original upper squeezed states.
