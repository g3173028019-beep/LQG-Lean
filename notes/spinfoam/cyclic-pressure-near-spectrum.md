[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact whole pressure extraction from actual cyclic EPRL histories, and unconditional positive near-principal trace concentration

This gives a true full-operator pressure determination procedure in terms of the original unmeasured periodic histories, with an explicit relative convergence scale and no spectral-gap assumption. It also gives an unconditional positive NEAR-principal trace concentration result for the original ordinary full dynamics, including in the joint large exterior spin/large depth regime. It does not replace the unknown actual geometric block overlap by a trace or assert a particular regular source already occupies the principal space.

Use the actual pointwise-reflected matched curved h family, its ordinary whole compact self-adjoint transfer T_h, and rho=||T_h||>0. The actual parity-rephased full operator Phi=F T_h F is completely positive on the direct sum of true half Hilbert-Schmidt matrix spaces (pointwise-mirror-full-transfer.md). Its genuine positive principal end is rho. As just proved in radial-cross-shell-pressure.md, T_h belongs to S_p for p>32/3 and has

    s_n(T_h) <= C J² n^(-3/32) (1+log(2+J+n))^B,
    c J^-48 <= rho <= C_epsilon J^(-7+epsilon) polylog J.

These bounds are on the whole original operator in the standard normalization, without intermediate projections, numerical Lorentz integration or selecting an artificial Kraus term. In particular every physical cyclic trace Tr(T_h^d) exists as its genuine ordinary spin-regulated periodic sewing limit for integer d>=11.

## 1. Odd actual periodic traces are nonnegative, despite signed ordinary amplitude histories

For every such d, Phi^d is a genuine CP map on the original block Hilbert-Schmidt space and trace class as a Hilbert-space operator. Pick finitely many actual seam-color blocks, and finite-rank projections Q_s in the corresponding half spaces H_s tending strongly to identity under an exhausting net. The finite matrix corner P acts by X_s -> Q_s X_s Q_s, zero on discarded seam blocks. P is both an orthogonal Hilbert-Schmidt projection and a completely positive corner map. In this proof P is used as a finite trace approximation only, NOT inserted into any actual intermediate step of Phi^d.

The finite compression P Phi^d P on its actual finite direct sum of matrix algebras is CP, because it is the compression of the whole already completed power. On each diagonal surviving matrix block its self-block transition has a finite Kraus decomposition X -> sum_alpha B_alpha X B_alpha† (cross-block transitions do not affect the Hilbert operator trace). In an actual orthonormal matrix-unit basis the Hilbert trace of X -> B X B† is

    sum_(i,j) <E_ij,B E_ij B†> = sum_(i,j) B_ii conjugate(B_jj)
                             = |Tr B|² >=0.

Summing all diagonal block Kraus contributions proves Tr(P Phi^d P)>=0. Since Phi^d is trace class, strong exhaustion by the finite corners implies trace norm convergence P Phi^d P -> Phi^d: approximate a trace-class operator by a finite-rank one first and then use strong convergence on the finite-dimensional subspaces. The ordinary physical trace is therefore

    Tr(T_h^d) = Tr(Phi^d) >=0        for every integer d>=11.      (1)

This proves positivity of the actual full periodic signed amplitude at these depths in the exact trace order, not positivity of each original term before its actual side sewings. The equality uses the true physical seam parity unitary F on the entire cap, so it does not presume a new probabilistic spin foam. The trace result at even d also follows directly from self-adjointness, but odd d is essential for the positive spectral-concentration result below. At general h without the proven reflection CP, only the even trace arguments are asserted.

## 2. Effective full normalized spectral size is polynomial, independent of a gap

Set S=T_h/rho, and write u_i=|lambda_i(S)| in decreasing order of absolute eigenvalue, including multiplicities. At least one positive eigenvalue equals one. Let

    Q=Tr |S|^12 = sum_i u_i^12.

By the sharpened uniform singular-value estimate above,

    u_i <= min(1, A i^(-a) (1+log(2+J+i))^B),
    a=3/32, A=C max(1,J²/rho).

This gives the quantitative effective spectral count

    Q <= C A^(1/a) (1+log(2+J+A))^B2
      <= C J^(1600/3) (1+log J)^B2 .                         (2)

Here no finite rank is assumed for the true full spectrum. To check the first bound set N0 to a sufficiently large integer of order A^(1/a)(1+log(2+J+A))^(B/a) (increase the fixed constant if necessary). The head through N0 contributes at most N0. For dyadic tail i in [2^l N0,2^(l+1) N0) the bound on u_i is at most C 2^(-a l)(1+l)^B because the chosen N0 absorbs the baseline A and logarithm. Thus that part of Q is at most C N0 2^((1-12a)l)(1+l)^(12B), summable since 12a=9/8. The lower bound rho>=cJ^-48 gives A<=C J^50, explaining 50/a=1600/3. This new finite uniform logarithmic overhead means long-depth spectral selection need not wait for an unknown uniform spectral gap or wait polynomially in J merely to suppress the total large spectrum. It is a size bound, not evidence that there are that many near-top eigenvalues.

## 3. The actual full pressure is squeezed by genuine even cyclic histories

Write Z_d=Tr(T_h^d), with d>=11. For integer k>=6 the actual even-depth trace is strictly positive. For k>=6 with 2k>=12 define two exact functions of the ordinary periodic amplitudes,

    L_k = sqrt(Z_(2k+2)/Z_(2k)),
    U_k = Z_(2k)^(1/(2k)).

Because every u_i<=1 and at least one u_i=1, all even trace sums satisfy

    rho^(2k) <= Z_(2k) <= rho^(2k) Q,
    0 < L_k <= rho <= U_k <= rho exp[(log Q)/(2k)].           (3)

The upper U_k decreases with k (the monotonic sequence of positive l^p norms). The lower L_k increases with k by Cauchy-Schwarz of the actual absolute spectral powers: Z_(2k+2)^2<=Z_(2k)Z_(2k+4). These inequalities follow from the entire spectrum of the original full operator; Z_d is not a trace of a preferred geometric compression.

A uniform lower error estimate also follows without any gap. Let D_k=Z_(2k+2)/(rho² Z_(2k)). For 0<delta<1 divide the true spectrum into u_i>=1-delta and its complement. The even normalized mass sum is at least one. On the first part 1-u_i²<=2 delta. On the complement, u_i^(2k)<=u_i^12 (1-delta)^(2k-12). Therefore

    1-D_k <= 2 delta + Q (1-delta)^(2k-12).                  (4)

Choosing delta=(log Q + log(k+1)+1)/(2k-12) whenever this is <1/2 (use k>=7) makes the tail at most 1/(k+1). The preceding polynomial Q upper shows U_k/rho ->1 and L_k/rho ->1 uniformly in the joint regime J->infty, k/log(2+J)->infty. More explicitly their relative errors are O((log(2+J)+log(k+1))/k) once that bound is small. No knowledge of the principal multiplicity or an actual subleading eigenvalue is needed. At fixed J the same formulas recover the true rho by physical cyclic histories, rather than merely sandwiching it by unrelated local semiclassical estimates.

This is an explicit, noncomputational pressure recovery theorem: to actually evaluate its numerical bounds requires the genuine periodic trace values. We have not performed huge trace sums or claimed an evaluated rho beyond the proven polynomial upper and lower. Both sequences are expressible in ordinary EPRL periodic sewing with the now justified finite spin regulator limit.

## 4. Unconditional positive near-peripheral TRACE weight from true adjacent depths

Consider the actual positive Hilbert-space trace-class operator

    W_k = S^(2k)(I+S)/2
        = (S^(2k)+S^(2k+1))/2,    k>=6.

This is just the arithmetic mean of two genuine unmeasured whole powers; the scalar spectral weight of lambda in [-1,1] is w(lambda)=lambda^(2k)(1+lambda)/2>=0. W_k is not asserted to be the actual transfer at a fractional physical time. It is a positive trace probe of two ordinary integer depths. It includes all actual inter-slice color and tag histories of those powers, and no selection of a preferred path. By (1),

    Tr W_k >= (1/2) Tr S^(2k) >= 1/2,

and in fact >=1 due to the actual positive top eigenvalue. In particular the odd signed continuation does not cancel the even trace normalization. Let

    E_delta^+ = 1_(S>=1-delta),   0<delta<1,
    pi_k = W_k / Tr W_k

be respectively the true full positive near-principal projector and normalized positive spectral trace state.

For a negative mode lambda=-u with u>=1-delta, its adjacent weight is (1-u)u^(2k)/2<=delta u^(2k)/2. Thus the total adjacent weight of all such modes, divided by Tr W_k, is no greater than delta by the actual odd trace nonnegativity. All other undesired modes have u<1-delta: their adjacent weight is at most u^(2k), so their total unnormalized weight is bounded above by Q (1-delta)^(2k-12). Dividing by Tr W_k>=1/2 yields

    Tr[(I-E_delta^+) pi_k] <= delta + 2 Q (1-delta)^(2k-12).   (5)

This is the genuinely unconditional near-positive-principal trace concentration on the WHOLE original normalized spectrum. It allows a negative peripheral eigenspace and does not assume the spectrum is PSD. Given any 0<b<1, choose

    delta = [log(2Q)+log(1/b)]/(2k-12),

provided delta<1/2. Then (5) is <=delta+b. For example the proven upper (2) and b=1/(k+1) supply delta=O((log(2+J)+log(k+1))/k). In the stated simultaneous k/log J->infty regime the positive near-top projector at a shrinking threshold thus carries trace mass tending to ONE. This is a stronger unconditional normalization result than a fixed-window geometric code or a local nonzero amplitude. It does NOT prove exactly-principal occupancy at a joint scale because distinct eigenvalues may approach 1 as J grows. At fixed h, compactness supplies the actual gap to the nonperipheral spectrum and W_k converges in trace norm to the true positive top projection (by dominated convergence with Q after any sufficiently large fixed depth). Hence its normalized trace state tends to the uniform trace state on that actual positive principal eigenspace, exactly eliminating any negative peripheral alternation. In particular odd trace positivity implies the actual negative peripheral multiplicity cannot exceed the positive one, also consistent with the existing peripheral algebra theorem.

For any genuine physical cap projection P (e.g. a true specified finite geometric color/shape test), W_k commutes with E_delta^+ and its complementary positive weight is controlled by (5). It follows directly that

    0 <= Tr(P pi_k) - Tr(P E_delta^+ pi_k E_delta^+) <= delta+b

with the above choice of delta. This identity is an endpoint diagnostic solely of the actual full unmeasured histories; it does not replace them by repeatedly projected geometric steps. If the true geometry block has positive weight in this trace probe, that weight is consequently located almost entirely at the actual positive near-peripheral spectrum. Nothing in (5) says Tr(P pi_k) is itself positive uniformly for any specified geometry, nor that it approaches a nonzero value in the joint limit. Source-free geometric principal overlap remains an actual separate research question.

## 5. Explicit regulator sufficient for relative periodic traces, distinct from norm-only powers

The earlier much smaller norm-error regulator is enough for true unmeasured power convergence in operator norm but not by itself for a TRACE at a growing total number of states. We supply the additional trace-class control required here. Let Ttilde be the true total-log spin regulator of radial-cross-shell-pressure.md, set A=S=T_h/rho, B=Ttilde/rho, and eta=||A-B|| (normalizing by the ORIGINAL rho here is for estimates, not a hidden modified physical trace). From the uniform singular tails and rank bounds for all cutoff maps, and the same dyadic summation as section 2, for eta<=1 one has

    ||A||_12^12 <= Qbar, ||B||_12^12 <= Qbar,
    Qbar = C J^(1600/3) (1+log J)^B2,

possibly increasing fixed constants; B's norm bound is at most 1+eta, a harmless factor two in the head estimate.

For any integer N>=13, expand A^N-B^N as the genuine telescoping sum of N terms A^i(A-B)B^(N-1-i). Select twelve among the other N-1 factors and apply Schatten Holder with exponent 12 to those twelve, ordinary operator norms to the remaining factors and to the middle difference. This gives directly

    ||A^N-B^N||_1 <= N eta Qbar (1+eta)^(N-13).              (6)

This is an actual full trace norm error, not a dimension times a single-entry approximation. Even physical normalized traces are at least one, so (6) controls their relative errors as well. For even trace root/ratio estimates and the even-plus-odd full periodic trace probe, one can choose the regulator with explicit budgets

    U_tr = 582 H + 3 log2(N+1)
                   + A0 log2(2+H+log2(N+1)),
    L_tr = ceil((32/3) U_tr),    R_tr = ceil((14/3) U_tr)

with fixed A0 large enough for all the fixed polylog exponents. Indeed radial-cross-shell-pressure.md gives eta<=C[J^(355/8) polylog*2^(-3L/32)+J^(314/7) polylog*2^(-3R/14)]. Multiplying by Qbar, the larger J exponent is 314/7+1600/3 = 12142/21 < 579 (exactly about 578.19), leaving several powers of J under 582. Thus N eta Qbar = O(J^-1/(N+1)^2), and (1+eta)^(N-13) is uniformly bounded. It follows that the physical normalized periodic traces from this regulator converge relatively for every even N=N(J)>=14, and their adjacent odd traces converge absolutely in the same normalization. In particular the pressure brackets and positive adjacent trace concentration above can be verified using actual physical finite periodic traces with explicit certified relative accuracy and no spectral-gap assumption. If only operator-norm powers are needed, the much smaller previous budgets remain sufficient; no unnecessarily large trace regulator is prescribed for that different task. These rigorous worst-case bounds still do not make the finite matrix computationally small, and no huge numerical computation was run.

## 6. Verification and scope

CyclicPressureNearSpectrum.lean supplies the exact finite ordered-field neighboring trace weight identity, negative-window suppression, the scalar normalized trace budget inequality, and uses the existing true finite Gram Cauchy theorem for consecutive moment ratio monotonicity. The actual reflection CP, finite matrix corner trace positivity, trace-class passage, whole-spectrum singular estimate and dyadic counting, exact periodic sewing and telescoping Schatten error are given in the analytical arguments above. No new geometric shape code, paper correction, altered dynamics or claim on unknown principal geometry weight is used. The new unconditional physics/mathematics content is genuine periodic trace positivity and pressure extraction with a logarithmic-in-J spectral-selection depth scale on the WHOLE original model.
