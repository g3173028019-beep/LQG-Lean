[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original open k=-1 LQC: exact relative physical scattering phase at infinite volume and scalar-clock flight-time bridge

CP13 established original Vandersloot model [arXiv:gr-qc/0612070](https://arxiv.org/pdf/gr-qc/0612070), exact difference equation Eqs. (71)–(77), source effective Hamiltonian Eq. (82) and area-gap/K relation (48)–(50). Follows `open-lqc-physical-clock-boundary.md` and its physical Gaussian volume-moment followup. This provides an independent positive dynamical comparison despite the original limit-circle/domain issue: the true spectral tail's relative phase derivative at infinite volume exactly reproduces the source effective scalar-clock approach to its finite endpoint. It also identifies the original effective scalar-clock interval and the proper-time Milne limit. Companion Lean concerns finite flux algebra; spectral products and effective integrals are analytical.

## 1. Exact spectral relative transfer at infinity

On an original positive-volume tail n=v/4 (offset allowed), the physical B-weighted recurrence is

    p_n(ψ_{n+1}-ψ_n)-p_{n-1}(ψ_n-ψ_{n-1})+q_z(n)ψ_n=0,
    p_n=n+1/2,
    q_z(n)=g n^{1/3}+z B(4n)/A,
    A=3κK/8, κ=8piG,
    B(4n)/A=(1/a)n^-1+O(n^-3), a=3κ/2=12piG,
    g=b/a, b=4^{4/3} κ gamma² V0^(2/3)/(6K^{4/3}).

Here z is the squared scalar-clock frequency, and the prior exact WKB theorem proved genuine solutions at every z with

    ψ_z^±(n)=n^-1/3 exp(±i S(n))(1+O_z(n^-2/3)),
    S(n)=(3/2)√g n^{2/3}+(g^{3/2}/24)log n

(where the indicated relative error is allowed to oscillate, and the chosen exact solutions have limiting WKB coordinates e_±). The fixed-frequency solutions are not reconstructed by sampling a continuum special function. For any real reference z0 their exact weighted Wronskian is the limit

    D=p_n(ψ_{z0,n}^+ ψ_{z0,n+1}^- -ψ_{z0,n+1}^+ ψ_{z0,n}^-)
      =-2i√g,

in fact constant in n by the true real recurrence. They may be chosen conjugate.

Write the exact flux basis M_n of these reference solutions as columns (ψ_{z0,n}^±, w_{z0,n}^±), where w_n=p_{n-1}(ψ_n-ψ_{n-1}). Let δq=q_z-q_z0. The perturbation of the true transfer matrix on these columns has first component -δq ψ_n/p_n, second -δq ψ_n. Since each reference column obeys ψ_{n+1}-w_{n+1}/p_n=ψ_n exactly, multiplication by the inverse M_{n+1} yields the precise relative coefficient equation c_{n+1}=(I+E_n)c_n,

    E_n=(δq/D) [
       ψ_{+,n}ψ_{-,n}      ψ_{-,n}²
      -ψ_{+,n}²           -ψ_{+,n}ψ_{-,n} ].

This is an exact variation of parameters, not just the leading continuum radial momentum. From q_z−q_z0=(z-z0) a^-1 n^-1+O(n^-3) and prior WKB error:

    E_n=(i(z-z0)/(2a√g)) n^-5/3 [
       1                 exp(-2iS(n))
      -exp(2iS(n))       -1 ] + O(|z-z0| n^-7/3).

The off-diagonal oscillations have tails ∑_{j≥n} j^-5/3 exp(±2iS(j))=O(n^-4/3): on dyadic blocks the phase-increment estimate as in the prior moment proof bounds partial sums by C N^{1/3}, then sum the weighted blocks. The diagonal summations obey ∑_{j≥n} j^-5/3=(3/2)n^-2/3+O(n^-5/3). The tail ordered product with limiting coordinate e_+ or e_- differs from I−∑_{j≥n} E_j by O(n^-4/3), because ∑||E_j||=O(n^-2/3) on each fixed spectral compact. This determines the first relative spectral correction rigorously:

    ψ_z^+(n)/ψ_z0^+(n)
       =1 - i [3(z-z0)/(4a√g)] n^-2/3 + O(n^-4/3),
    ψ_z^-(n)/ψ_z0^-(n)
       =1 + i [3(z-z0)/(4a√g)] n^-2/3 + O(n^-4/3).

The ratio is legitimate on a far tail because the reference leading mode is nonzero and the opposite/reference ratio stays bounded. The error is uniform on compact complex z neighborhoods of a fixed z0; the tail product is analytic there by absolute summability on compact z sets, so the differentiated error is also O(n^-4/3) by Cauchy estimates on a smaller compact. This matters because clock flight time is a frequency phase derivative, not merely a pointwise phase estimate.

Take z0=0 as the reference, z=omega², and omega>0 fixed. The argument of the relative plus outgoing coefficient has

    -d_omega arg(ψ_(omega²)^+(n)/ψ_0^+(n))
       = 3 omega/(2√(ab)) n^-2/3+O_omega(n^-4/3).

The minus branch has opposite sign. This derivative is the remaining scalar-clock delay from large n to the infinite-volume asymptotic reference phase; sign depends on incoming/outgoing clock convention, and the magnitude is invariant under an energy-independent phase reference for the infinite endpoint. The real limit-circle symplectic form there has constant nonzero Wronskian, so a separated self-adjoint boundary condition identifies the two tail amplitudes by a unit-modulus fixed phase (zero net flux); more general two-tail coupling is a separate extension choice. The local relative phase above applies before imposing that arbitrary global boundary and does not assert which extension is selected physically.

## 2. Actual original effective Hamiltonian: same clock delay coefficient

The source Eq. (82) uses the large-v (classical inverse-volume) effective Hamiltonian with actual improved mu and negative spatial curvature:

    H_eff= -3 sqrt(p)/(κ gamma² mu²) sin²(mu c_conn)
              +3 sqrt(p) V0^(2/3)/κ + p_phi²/(2 p^(3/2)),

for p>0, mu²=Delta/p. Its K is related to Delta by K²=2κ gamma/(27 Delta) (Eq. 50), so there is no need to fix an extra numerical K to normalize the effective angle. Put n=v/4, k=2 mu c_conn. The source canonical bracket {c_conn,p}=κ gamma/3 and given v=K (6p/(κgamma))^{3/2} imply {k,n}=1. Solving H_eff=0 for positive p_phi=omega gives exactly, for this source effective Hamiltonian,

    omega²=4a n² sin²(k/2)-b n^{4/3},

with precisely the same a,b as in the above true operator. The kinetic coefficient is independent of the choice of K consistent with Delta (the relation cancels it). The leading negative curvature coefficient follows directly from 6V0^(2/3)p²/κ and the actual volume relation.

Hence

    |dn/dphi|=(1/(2omega))
       sqrt[(omega²+b n^{4/3})(4a n²-b n^{4/3}-omega²)].

There is one positive bounce root n_b of 4a n²−b n^{4/3}=omega² (above the zero of 4a n²−b n^{4/3}, where the expression is strictly increasing). The expanding branch runs to infinite n without a recollapse. Its scalar-clock time to infinity is finite for any omega>0, and from a large finite n it is

    phi_infty-phi(n)
       =2omega ∫_n^∞
         dy /sqrt[(omega²+b y^{4/3})(4a y²-b y^{4/3}-omega²)]
       =3omega/(2√(ab)) n^-2/3+O_omega(n^-4/3).

The asymptotic follows by uniform large-y expansion: both factors are positive there and the integrand is (omega/√(ab)) y^-5/3(1+O(y^-2/3)). This is precisely the actual **quantum phase derivative** coefficient in part 1, with the same normalization and sign for the outward flight magnitude. It provides an independent dynamical bridge for the original open curvature branch. It also confirms the infinite-volume endpoint can lie at finite scalar time, rather than assuming the oscillator's unitary extension parameter is an ordinary small-volume bounce boundary.

In lapse-one proper time tau the source has dphi/dtau=p_phi/V, V=4 L n, L=(κgamma/6)^{3/2}/K. Then

    d tau/dn = (4L/√(ab)) n^-2/3(1+O(n^-2/3)),
    tau ~ (12 L/√(ab)) n^{1/3},
    physical scale factor a_FRW=(4L n/V0)^{1/3}.

The explicit a,b,L constants give (12 L/√(ab))/(4L/V0)^{1/3}=1. Hence a_FRW/tau→1, recovering proper-time Milne behavior despite the finite massless-scalar clock endpoint. This is a physical asymptotic reference, not extension of a finite-observable chart through infinity.

## 3. Full effective scalar-clock interval, including the bounce constant

For large omega, let n_b~omega/(2√a) be the actual bounce root, n_c=b^-3/4 omega^{3/2} the curvature-dominance crossover (not a recollapse), and n_* =omega^{5/4} intermediate. One arm from bounce to infinity is

    T_arm=2omega ∫_{n_b}^∞
         dn /sqrt[(omega²+b n^{4/3})(4a n²-b n^{4/3}-omega²)].

For n_b≤n≤n_*, compare the second factor by integrating its derivative from the actual root: it is 4a(n²-n_b²)(1+O(omega^-2/3)); the first factor is omega²(1+O(omega^-1/3)). Thus the lower arm region gives

    (1/√a) [log(n_*/n_b)+log2]+o(1).

For n≥n_*, the second factor is 4a n²(1+O(omega^-1/2)), uniformly to infinity. The integral relative error times its logarithmic magnitude is o(1), and the upper region gives

    (1/√a)∫_{n_*/n_c}^∞ du/[u sqrt(1+u^{4/3})] +o(1)
     =(1/√a)[log(n_c/n_*)+(3/2)log2]+o(1).

The last integral follows from q=u^{4/3}, h=√(1+q). Combining with n_c/n_b~2√a b^-3/4 omega^{1/2} gives the complete contracting infinite-volume limit through bounce to expanding infinite volume:

    T_open(omega)=2 T_arm
       =(1/√a) log(omega/beta_open)+o(1),
    beta_open=b^{3/2}/(128 a).

It is finite for each nonzero frequency, and grows logarithmically at high omega. If b were the same absolute curvature magnitude as in the corresponding positive-curvature model, its logarithmic constant has exactly the same algebraic form as the closed cycle period derived independently, but it describes a single open bounce between infinite-volume ends rather than a recollapse. We have not inferred a quantum eigenfrequency spacing or global reflection delay from this effective expression; the proved exact quantum bridge above is the local relative phase at the infinite-volume end. Exact continuation of a physical packet through that end depends on the unspecified self-adjoint extension identified in the preceding packets.

## Scope

True quantum WKB relative phase and actual effective far-field time-of-flight agreement are derived with original parameters; this does not remove the established volume-moment divergence or select an extension. It does show that the boundary is physically a finite scalar-time/infinite proper-time endpoint and that a correct quantum dynamical comparison remains possible using relative phase rather than a generically divergent mean volume. No alternative theory, new matter sector, or unrequested parameter scan is introduced.
