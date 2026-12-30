[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A nondegenerate four-dimensional physical scalar history code with actual interior volume motion

We now construct a positive-volume, strictly positive scalar-clock code whose genuine full source dynamics has nontrivial bounded interior-volume motion over finite ORIGINAL scalar time. Its positive-volume probability can be arbitrarily close to one in the original controlled large-finite-beta regime, rather than only the rare positive-volume spectral probability of an extremely narrow energy shell. The normalized volume contrast remains of fixed size as the Euclidean perturbation parameter tends to zero. This relies on an exact finite magnetic calculation on the true spin-two root and a uniform functional-calculus comparison with the unchanged full graph-changing source.

## 1. Original root, actual finite operators

Use the same actual ALM scalar source and true all-loop fixed old spin-two four-ray sector as alm-positive-scalar-clock-actual-volume-transition.md. In the positive intrinsic weight and original alpha=3 convention set

    L=2 C_L, E=C_E+C_E^dagger, B_lambda=L+lambda E,
    lambda=1/(1+beta²), s(lambda)=(1+beta²)/(32 pi G beta²).

The genuine physical source unitary at scalar field time t is

    U_lambda(t)=exp[-it sqrt(2s(lambda)) sqrt((B_lambda)_+)/hbar].

All chosen finite nonzero lambda correspond to the original allowed finite beta. L is graph preserving and strictly positive on the all-individual-spin-two sector by the previously proved shifted Lorentz inequality. We take an arbitrary self-adjoint source realization B_lambda agreeing on the true finite source core, not a finite matrix truncation of the evolving state.

At the actual loop-free gauge-invariant four-spin-two root write H_ij=2J_i dot J_j and P=-[H_12,H_23]^2=(4Q_123)^2. The root AL volume is a fixed positive constant times P^(1/4) (the choice of phases of Q and normalization constant do not affect commutators). Use the genuine five-dimensional recoupling basis obtained by projecting the actual crossed double spin singlet onto H_12 pair channels r=0,...,4, multiplying by 5. It has positive diagonal Gram weights 25(2r+1). The independent exact Schwinger-polynomial replay in alm_spin2_positive_root_volume_replay.py constructs all five vectors directly in the genuine degree-four magnetic tensor representation: verifies their pair eigenvalues, exact gauge closure, norms and orthogonality, then computes P by the actual commutator product. No imported numerical eigenvectors or fitted 6j data are used.

In this basis P has the exact matrix

    [ 192        0       -672          0          0       ]
    [   0      3312/5       0       -4032/5       0       ]
    [-672/5      0       7440/7       0       -20736/35  ]
    [   0      -1728/5      0        4608/5       0       ]
    [   0         0      -2304/7       0        2304/7    ].

The actual volume-zero ray is z with coordinates (7,0,2,0,2); the tridiagonal simple-bond recurrence proves its uniqueness. For each r let R_r be the sum of the three genuine pair spectral projections (12),(13),(14) onto r. Complementary pair equality on Gauss invariant tensors means

    L_root=4 kappa_2 sum_r ell_r R_r,
    ell_r=sqrt(36-D_r²-D_r) [-pi/3+arccos(D_r/6)],
    D_r=r(r+1)/2-6.

The factor four is the four ordered occurrences of each complementary-pair class in the original full Lorentz sum. The exact magnetic replay gives R_r z = gamma_r z with gamma=(7/5,0,4/7,0,36/35), agreeing with three times the zero-vector pair weights already independently obtained from the Heron recurrence. Thus L_root leaves z invariant. Because L_root is self-adjoint in the genuine magnetic norm, its four-dimensional V-positive orthogonal complement S also reduces it. This is an exact statement about the actual graph-preserving intrinsic component, not a claim that the full unsandwiched graph-changing Hamiltonian preserves that complement.

## 2. True intrinsic volume motion inside the nondegenerate root complement

Even on this V-positive root complement the intrinsic dynamics does NOT reduce to a diagonal volume scalar. In the same exact weighted basis consider coordinate (0,2) of [sum_r ell_r R_r,P]. Only four entries of each R_r are needed, namely R_00,R_02,R_04,R_22. Their exact values, computed by the independent original magnetic spectral-polynomial projections, are

    r=0:   27/25,  2/5,      18/25,   2/5
    r=1:    6/25,  3/5,     -36/25,   3/10
    r=2:    2/5,  -3/7,      36/35,  107/98
    r=3:   14/25, -8/5,      -9/25,  32/35
    r=4:   18/25, 36/35,      9/175, 72/245.

The corresponding exact commutator coordinate from the above P matrix is
    -672 R_00+(7440/7-192) R_02-(2304/7) R_04+672 R_22.
Multiplying by 35/1728 yields the true linear combination

    C=-7 ell_0+21 ell_1-5 ell_2-21 ell_3+12 ell_4.

Its sign can be certified without numerical arccos. Here ell_0=sqrt(6)*2pi/3>=8pi/5, and ell_2=sqrt(30)*pi/3>=9pi/5 by squaring the rational lower roots 12/5 and 27/5. At r=1, D=-5, cross magnitude 4; because 5/6<sqrt(3)/2, arccos(-5/6)<5pi/6, so ell_1<=2pi. At r=3, D=0, cross magnitude 6, so ell_3=pi. At r=4, D=4, cross magnitude 4; the alternating cosine upper estimate
    cos(9/10)<=1-(9/10)^2/2+(9/10)^4/24
              =149361/240000<2/3
proves arccos(2/3)<9/10<=3pi/10 (using pi>3). Thus ell_4<=-2pi/15. These exact conservative bounds yield the strict inequality

    C <= -4pi/5 <0.

Hence [L_root,P] is nonzero. Since both L_root and P preserve the zero ray and its complement S, this noncommutation necessarily occurs in that genuine four-dimensional positive-volume root space. If L_root commuted with actual AL volume there it would commute with P, its fourth power up to a positive constant; if sqrt(L_root) commuted with that volume it would commute with its square L_root. Thus the positive scalar intrinsic comparison on S has a genuine noncommuting actual AL volume spectral effect. This is an exact angular-channel result and not a mere graph-creation signal.

## 3. Uniform finite real-clock physical code controlled by the original full generator

We use L only as the original graph-preserving part in the perturbative comparison, not as the true physical generator at finite beta. Choose a fixed smooth cutoff chi with compact strictly positive support in B-frequency units, identically one near all finite root L eigenvalues and the L spectra on the actual first E-image of every root vector. This is possible by the proven strict positivity of all those finite intrinsic blocks. Let
    J_raw(lambda)=chi(B_lambda)|_S.
The true positive-spectral Fourier/Duhamel estimate of alm-positive-scalar-clock-actual-volume-transition.md gives
    J_raw(lambda)u=u+O(lambda²)||u||
uniformly on the whole finite-dimensional S, because the plateau derivative is exactly zero for all relevant positive endpoints. Its Gram matrix is positive for small lambda and equals I+O(lambda²). Hence
    J_lambda=J_raw(lambda)(J_raw(lambda)^*J_raw(lambda))^(-1/2)
is an exact isometry from the complete four-dimensional S to the genuine positive physical scalar spectrum. It too differs from the original root inclusion by O(lambda²) in operator norm on S. All actual vectors in its image lie in a common compact strictly positive B_lambda band; their scalar momentum under the ORIGINAL full source has strictly positive finite minimum and maximum. The exact original QSD/Master physical-point sector and physical norms are inherited by the selected source realization.

For a prescribed finite original scalar time horizon T, write c_lambda=sqrt(2s(lambda))/hbar and define the compact supported smooth functions
    f_(lambda,t)(x)=chi(x) exp[-it c_lambda sqrt(x)],  |t|<=T
(on x<=0 set zero). c_lambda stays in a compact positive interval as lambda->0 because s(lambda)=1/[32 pi G(1-lambda)]. The support is separated from zero, so the derivatives of f of every fixed order, and their Fourier weighted L1 norms with weight |u|, are uniformly bounded for |t|<=T and small lambda. This last assertion follows directly by finitely many integrations by parts for compactly supported smooth functions. The finite-root Duhamel estimate for B_lambda minus L therefore yields

    || U_lambda(t) chi(B_lambda)u
          - exp[-it c_lambda sqrt(L)] u || <= C_T lambda ||u||

uniformly for every u in S, with the original full graph-changing unitary on the first term. It does not require graph-neighbor bounds on U_lambda at large |t| or any global source semiboundedness. Correcting the Gram of the input code costs only O(lambda²). Consequently

    sup_|t|<=T || U_lambda(t) J_lambda
                - J_lambda exp[-it c_lambda sqrt(L_root)] ||_S
        <= C'_T lambda.                                      (1)

This is a controlled finite ORIGINAL scalar-clock comparison of the complete selected four-dimensional physical code. The single same true parameter c_lambda is used on both sides, not chosen as a fit. The code does not have to be invariant under the full source; the norm control in (1) is what justifies its finite-clock use.

Let g_root>0 be the least nonzero AL volume eigenvalue of the finite root, and let P_low be the spectral effect V<g_root in the full graph sector. The intrinsic comparison trajectory never leaves S and has exactly zero P_low norm. The same norm estimate then proves

    sup_|t|<=T Pr_[U_lambda(t)J_lambda u](V<g_root)
          <= C''_T lambda²,

for every normalized root code vector u. This is about the genuinely measured AL volume on arbitrary current loop graphs. No conserved-area volume estimator is substituted. For each finite horizon, genuine strictly positive scalar physical states with the actual nondegenerate quantum-scale root volume threshold can thus be prepared to arbitrarily high probability by sufficiently large finite beta. The statement neither changes beta along a state history nor confuses lambda->0 with the user’s large-k continuum limit.

## 4. Nonvanishing absolute volume contrast at finite actual scalar time

Inside the intrinsic positive complement S, the noncommutation proved in section 2 implies that some genuine bounded volume spectral projection P_vol has nonzero cross matrix element A>0 between normalized eigenvectors u,v of positive L_root with distinct eigenvalues ell_u,ell_v. This follows by decomposing the finite noncommuting effect into the finite L_root spectral eigenspaces; phases may make A real positive. On the intrinsic coherent plus/minus inputs (u±v)/sqrt(2), the volume-band probability difference is exactly

    C_0(t)=2 A cos(c_lambda(sqrt(ell_v)-sqrt(ell_u))t).

A is a fixed finite root matrix element and does not shrink with lambda. Its actual frequency separation remains strictly positive and tends to a finite nonzero constant as lambda->0. The initial calibration and successive half-periods are therefore at ordinary finite scalar times, not at a shrinking high-spin clock.

Apply the genuine code isometry J_lambda to both inputs and evolve by the full original U_lambda. Bounded effect expectations differ from their finite intrinsic comparison by at most twice the Hilbert norm difference, so the actual probability contrast differs from C_0(t) by O_T(lambda) uniformly on the same finite clock interval. At successive intrinsic half-periods within that interval it has strictly positive and strictly negative values of absolute size at least A once lambda is sufficiently small. At these same times the genuine measured volume is >=g_root with probability at least 1-O_T(lambda²) on both actual physical histories. Arbitrarily many such finite cycles can be retained by selecting a finite horizon and sufficiently large finite beta. This is a robust positive-volume physical scalar geometric response with nonvanishing absolute contrast in the controlled parameter limit, rather than only a tiny calibrated contrast in rare narrow-band states. It is compatible with the earlier scalar zero-volume mixing theorem: leakage into V-zero is small on these specially prepared finite-time histories, not forbidden by the full scalar generator.

This is a four-dimensional local physical geometry result at fixed ordinary spin two, not a proof of macroscopic smooth GR metric propagation or a k->infinity normalized-volume trajectory at fixed physical beta. The parameter restriction and finite horizon are explicit. It uses the genuine scalar positive spectrum and the complete full-source unitary; no bare intrinsic-source trajectory is presented as the actual finite-beta dynamics.

**Independent verification.** alm_spin2_positive_root_volume_replay.py executed successfully using only exact Fraction magnetic tensor arithmetic. It checks gauge closure and Gram, the exact P matrix, R_r z eigenvector identities, the four relevant entries of all five R_r and the actual commutator coordinate [-7,21,-5,-21,12]. ALMScalarRootPositiveVolumeMotion.lean kernel-checks the corresponding rational commutator coefficients, radical and cosine-polynomial bounds, strict sign, root weight identities, quadratic persistence and finite contrast stability. The genuine source functional calculus and spectral interval comparison are the analytic argument above, using the previously checked actual physical sector and strictly positive intrinsic operator.
