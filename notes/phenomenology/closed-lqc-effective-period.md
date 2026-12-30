[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual APSV k=1 LQC effective full-cycle scalar-clock period equals the quantum integrated spectral coefficient

CP13 original k=1 LQC branch, following `closed-lqc-physical-weyl.md`. Primary source APSV [arXiv:gr-qc/0612104v2](https://arxiv.org/pdf/gr-qc/0612104), Eq. (6.2) actual effective Hamiltonian, Eq. (6.3)–(6.5) undifferentiated constraint/clock, with volume definition (2.20) and area gap (2.19). Their Eq. (5.3) and (5.4) are numerical spectral spacing/period comparisons. We derive the analytic full period and its exact logarithmic constant, and a proper-time comparison with classical GR. The finite Lean file verifies algebraic turning factors and normalizations; the turning-point estimates are analytic. No assertion about the full individual quantum gap asymptotics is made.

## 1. Exact actual effective Hamiltonian reduced in scalar time

Use hbar=1, ell_Pl²=G. At v>1, source A(v) in Eq. (2.26) is exactly negative and linear in v; source B(v)>0. Set

    M(v)=(8 pi gamma G/6)^(-3/2) B(v),
    z=bar_mu(c_conn-ell0/2),
    t(v)=bar_mu ell0/2,
    D(v)=(1+gamma²)t(v)²-sin² t(v).

The literal Eq. (6.2) is A_source(v)[sin² z+D(v)]/(16piG)+M(v)p_phi²/2. We use this Hamiltonian directly rather than any expanded printed Friedmann product. Multiplying the constraint by 2/M and using Eq. (2.19),(2.21),(2.26), with | |v−1|−|v+1| |=2 for v>1, gives the exact reduced positive-frequency constraint

    omega²=p_phi² = A_eff(v) sin² z + U(v),
    A_eff(v)=3 pi K G v/B(v),
    U(v)=A_eff(v)D(v).

The last U is precisely the original diagonal curvature correction in quantum Eq. (2.31): t²=ell0²/(9 K^{4/3}v^{2/3}), so the first piece produces 3K v(t²−sin²t) and the gamma² t² piece gives (ell0² gamma²/3)(v/K)^{1/3} after common factors. Thus the effective and quantum diagonal coefficients have the same genuine normalization. No parameter translation between inequivalent gap conventions.

The canonical source bracket {c_conn,p}=8piG gamma/3 and source volume v=K [p/(4pi gamma G/3)]^{3/2} give {z,v}=2 (bar_mu sqrt(p)=sqrt(2sqrt(3) pi gamma G), and the precise K cancels to 2). Set n=v/4, k=2z, then {k,n}=1 and the effective clock generator is

    h(n,k)=sqrt(A(n) sin²(k/2)+U(n)),
    A(n)=A_eff(4n), U(n)=U(4n).

In the notation of the quantum Weyl law from the prior packet,

    A(n)=4 a n²(1+O(n^-2)),
    U(n)=b n^{4/3}(1+O(n^-2/3)),
    a=12piG, b=4^{4/3}pi G ell0² gamma²/(3K^{4/3}).

These expansions can be differentiated to any fixed order on the high-volume tail by the exact B and trigonometric formulas. In particular A'(n)=8 a n(1+O(n^-2)), U'(n)=(4b/3)n^{1/3}(1+O(n^-2/3)).

For sufficiently large conserved omega the relevant physical bounce/recollapse component is entirely at large n, bounded by the unique roots there

    A(n_b)+U(n_b)=omega² (bounce sin²=1),
    U(n_r)=omega² (recollapse sin²=0).

Both equations are strictly increasing on the tail, n_b<n_r, and

    n_b=(omega/(2√a))(1+O(omega^-2/3)),
    n_r=(omega²/b)^{3/4}(1+O(omega^-1)).

The true Hamilton flow has |dn/dphi|=|∂h/∂k|, giving

    (dn/dphi)² =
        (omega²-U(n))(A(n)+U(n)-omega²)/(4 omega²).

Both endpoints are simple roots at high omega and the integral of reciprocal velocity is finite. The projected volume therefore undergoes one full bounce-expand-recollapse-contract-bounce cycle in

    T_phi(omega)=4 omega∫_{n_b}^{n_r}
          dn / sqrt[(omega²-U(n))(A(n)+U(n)-omega²)].

This is directly the effective Hamiltonian trajectory of the source, not a guessed timescale based on eigenvalues.

## 2. Exact scalar-clock logarithmic constant

Choose intermediate n_* = omega^{5/4} (fixed numerical units; arbitrary fixed reference scale has no effect). For n_b≤n≤n_*, U(n)/omega²=O(omega^-1/3). Using the derivative expansions, since n_b~omega,

    A(n)+U(n)-omega² =
        4 a (n²-n_b²)(1+O(omega^-2/3)),

uniformly all the way to the lower endpoint (integrate A'+U' from n_b). Hence the lower portion of the exact period is

    T_low=(2/√a) arcosh(n_*/n_b)+o(1)
         =(2/√a)[log(n_*/n_b)+log2]+o(1).

The error is O(omega^-1/3 log omega) after integrating the *relative* comparison, so this includes the true moving endpoint and the full constant. At n_*≤n≤n_r, A+U−omega²=A(1+O(omega^-1/2)) uniformly (U/A small as n^-2/3). By integrating the exact U' asymptotic backward from n_r we have

    omega²-U(n)=b(n_r^{4/3}-n^{4/3})(1+O(n_*^-2/3)),

again uniformly including the upper endpoint. Consequently

    T_high=(2/√a)∫_{n_*/n_r}^1 du/[u sqrt(1-u^{4/3})]+o(1)
          =(2/√a)[log(n_r/n_*)+(3/2)log2]+o(1).

For the last evaluation use q=u^{4/3}, then h=√(1-q); the elementary primitive yields the lower-cutoff expansion log(1/u)+(3/2)log2. The factors have been compared using derivatives and actual roots, not by moving a singular integration endpoint without control.

Combine the halves and insert the exact turning asymptotics:

    T_phi(omega)
      =(2/√a)[log(n_r/n_b)+(5/2)log2]+o(1)
      =(1/√a)[log omega-(3/2)log b+log a+7log2]+o(1)
      =(1/√a) log(omega/beta)+o(1),
      beta=b^{3/2}/(128a)=(3/16)pi^{5/2}gamma³√G.

This is exactly the beta found independently by the quantum two-term weighted Jacobi Weyl law. For one independent physical tail the effective action derivative T_phi/(2pi) is therefore the derivative of the complete two-term quantum *integrated leading expression*, namely alpha log(omega/beta), alpha=1/(2pi√a). More concretely, if N_eff is the effective phase-space area/(2pi) below h=omega (on one tail), its derivative is this actual period; integrate the displayed asymptotic to obtain

    N_eff(omega)=alpha omega[log(omega/beta)-1]+o(omega).

The finite low-volume region, irrelevant at high omega, contributes at most a constant to the action. The exact quantum N_tail-N_eff=o(omega) from the prior independent bracketing. Both constants agree, not just the growth power. The generic count of the full parity-identified two-ended lattice is twice this one-orientation branch; it does not mean each effective orbit needs half the scalar-clock period. No individual quantum spacing error is extracted by differentiating an unspecified counting remainder.

## 3. Proper-time cycle is asymptotically the classical GR value

This source Hamiltonian has lapse 1; its exact clock rate is dphi/dtau=M(v) omega (Eq. 6.4). With L=(8pi gamma G/6)^{3/2}/K, the physical volume is V=L v=4L n, and M(v)=1/V(1+O(n^-2)). Therefore the actual full proper cosmic time is

    T_tau = 4∫_{n_b}^{n_r}
       dn /[M(4n) sqrt((omega²-U)(A+U-omega²))].

On the lower region n≤n_* use the same relative comparison: the integrand after multiplying by V behaves as constant n/[omega sqrt(n²-n_b²)], so its integral is O(n_*/omega)=O(omega^{1/4}), negligible compared to omega^{1/2}. On the upper region, the exact derivative comparisons give uniformly relative to the integrable reference expression

    T_tau ~ (8L/(√a omega)) n_r ∫_0^1 (1-u^{4/3})^-1/2 du
          = (6L/(√a omega)) n_r B(3/4,1/2),

where B here is the Euler beta function, not the inverse-volume eigenvalue. This is a finite leading coefficient including the recollapse region, while the high-density bounce duration is lower order on the proper-time scale.

To identify the classical geometry, let a_rec be the physical S³ radius at the actual effective recollapse, V_r=4 L n_r=2 pi² a_rec³. The explicit b,c,L constants imply

    omega² ~ (3/(4 pi G)) V_r²/a_rec²,
    a_rec ~ (G/(3 pi³))^{1/4} sqrt(omega).

This is the classical massless-scalar closed FRW recollapse normalization; derive alternatively by inserting the leading curvature term U=c v^{4/3} into omega²=U and the exact volume relation. Thus

    T_tau/a_rec → (1/2) B(3/4,1/2).

Independent classical GR calculation: for massless homogeneous scalar on round S³, rho=p_phi²/(2 V²), the lapse-one equation during expansion is (da/dtau)²=a_rec^4/a^4−1. The singular classical expansion plus contraction duration is
2 a_rec∫_0^1 u²/(1-u⁴)^{1/2}du=(a_rec/2) B(3/4,1/2). Hence the true source effective nonsingular cycle has the same leading proper-time duration as the corresponding classical big-bang–big-crunch cycle while its scalar-clock period grows logarithmically with p_phi (classical scalar time diverges at each singularity). The precise finite scalar-clock period constant comes from *both* the quantum-density bounce and the spatial-curvature recollapse.

This yields a dynamical validation of the original effective closed LQC in its high-frequency semiclassical regime, at the level of two independent analytic invariants: actual quantum integrated frequency density and actual effective trajectory period; also the classical lapse-one recollapse time. It does not prove coherent-state tracking through arbitrarily many cycles, absence of quantum dispersion, or any local eigenvalue gap theorem.
