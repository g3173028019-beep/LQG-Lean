[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed connection-holonomy LQC: true quantum propagation through an entire alternating two-bounce cycle

CP13 original Corichi–Karami [arXiv:1105.3724](https://arxiv.org/pdf/1105.3724), Eqs. (37)–(38) exact symmetric ordered quantum operator, Eq. (45) effective Hamiltonian and two alternating bounce types. This follows the separate rigorous essential self-adjointness/two-term Weyl result and local actual physical quantum bounce packet. Here the true original physical positive-frequency unitary is shown to track a single semiclassical packet throughout a full alternating cycle (two bounces and two recollapses), in a physically standard restricted gamma range. The proof is analytic discrete Gaussian propagation using the exact ordered operator; the companion Lean gives finite algebraic normalizations only. It is not a full coupled LQG theorem or unlimited-time coherent tracking.

We work in the invariant exceptional positive tail v=2,4,... with n=v/2, the source physical B-weighted operator unitarily conjugated to counting-measure ell². From the prior packet its exact semibounded constraint Theta is essentially self-adjoint, confining and has a unique discrete positive-frequency clock H=√Theta_+. Assume matched source's physical parameter normalization and gamma²>1/24 (satisfied by the usual gamma≈0.2375). Let a>0, D0>0 as in the previous actual quantum packets, b=a gamma² D0²; the leading actual symbol is

    q(n,k)=a n²[(sin k-D)^2+gamma²D²], D=D0 n^-1/3.

The source effective positive Hamiltonian is h=√q. Let w=omega≫1, N=w/√a. We consider its orbit h=w beginning at the larger-volume bounce k=pi/2. The sign convention for the physical unitary can reverse the clock; the alternate sequence of the two bounces is unchanged.

## 1. Exact midpoint ordered quantum symbol to bounded accuracy

The true original density-conjugated matrix is finite-band in n, step j∈{-2,-1,0,1,2}. On a large positive tail write it in discrete Weyl midpoint form

    (Theta u)_n=sum_j theta_j(n+j/2) u_(n+j).

The Fourier symbol theta(n,k)=sum_j theta_j(n)e^(ijk) uses the physical sine convention of the previous packets (reverse k if necessary). Here the exact ordered source Eq. (37), rather than its expanded printed expression, matters. Directly from it, theta=q+r with each Fourier coefficient of r bounded and its m-th fixed derivative O(n^-m) on the tail. Verification:
- The j=±2 coefficient has the endpoint factors B^-1/2 V^1/4 at neighboring ends of a two-step edge and intermediate V^1/2. Center at the intermediate n: each pair of endpoint powers is symmetric, hence its first relative correction O(n^-1) cancels. The leading order is n² with relative O(n^-2), giving absolute O(1).
- The diagonal part of the square has the symmetric pair V_(n+1)^1/2+V_(n-1)^1/2 and the centered outer powers, so the same O(1) bound holds.
- The source linear sine term has conjugate j=±1 entries with endpoint powers B^-1/2 V^1/3. Their centered product is n^(5/3) with relative O(n^-2), error O(n^-1/3); the curvature diagonal has analogous O(n^-2/3) error.
- These derivative bounds follow to every fixed order from the explicit smooth volume powers and the exact inverse-volume asymptotic expansion. The finite core is irrelevant to the midpoint tail analysis and will be avoided by the packets.

This improves the naive row-centered O(n) error to a bounded midpoint-symbol error, essential on logarithmically long clock intervals.

## 2. Entire source effective orbit and variational stability on its logarithmic time scale

Write x=sin k-D. Then the genuine radial derivative is

    q_n=2 a n[x²+(D x)/3+(2/3)gamma² D²].

The bracket is (x+D/6)²+(24 gamma²-1)D²/36. Therefore with the stated gamma range it is uniformly comparable to x²+gamma² D². At fixed h=w this gives

    c w²/n ≤ q_n ≤ C w²/n.

For every k the positive equation q(n,k)=w² has a unique positive root n=n(k;w), since q is strictly increasing radially, tends to zero as n→0 and to infinity as n→infinity at any fixed k. On that orbit c N≤n≤C N^{3/2}, |sin k-D|+D≤C w/n and

    dh/dn=q_n/(2w) ~ w/n.

Thus k decreases strictly, and the orbit completes a full two-bounce cycle when k decreases by 2pi. Its bounces occur at k=pi/2 and -pi/2 and the return at -3pi/2; the intervening two recollapses are the two points sin k=D at n_r=b^-3/4 w^{3/2}. The two minimum volumes have the true asymptotics

    n_±=N±D0 N^{2/3}+O(N^{1/3}).

The period is O(log N). To see this without assuming a numerically fitted period, parameterize time by k:

    dt/|dk|=G(k;w)=2w/q_n(n(k;w),k) ~ n/w.

As |sin k|≤C w/n and n/w≤C N^{1/2}, this is bounded by C min(N^{1/2},1/|sin k|), whose integral over a fixed complete cycle is O(log N). The same applies to any fixed finite number of cycles.

A crucial additional fact is that the linearized Hamiltonian flow is only polynomial-logarithmically distorted after natural adaptive rescaling, not exponentially in this time. At fixed k, implicit differentiation gives

    ∂_logw log n = 2w²/(n q_n)=O(1),
    |∂_logw G|≤C G,

since q_nn/q_n=O(1/n) on the actual orbit. Thus the derivative of elapsed time at fixed final k along a fixed finite number of cycles is O(log N). At fixed elapsed time, implicit differentiation of the time integral instead gives

    |∂_logw k| ≤ C (w/n) log N,
    |∂_logw log n| ≤ C log N,

using |∂_k log n|=|q_k/(n q_n)|≤C n/w. Time-shift variations themselves obey |n'|/n+(n/w)|k'|≤C. At the initial bounce an arbitrary small phase-space variation in natural normalized coordinates (δn/√N, √N δk) decomposes into an energy variation δlogw=O(N^-1/2) and a time shift O(N^-1/2): the q_n derivative is bounded away from zero after division by w and k' at the extremum is nonzero, while q_k=0. Combining these maps, the actual linearized flow from the initial bounce to each time on the stated interval has matrix norm O(log N) in the adaptive coordinates

    (δn/L_t, L_t δk),    L_t=n(t)/√N.

The rescaling is symplectic, so the inverse has the same O(log N) bound by determinant one in two dimensions. This proof uses exact one-degree-of-freedom flow geometry; invoking an unrestricted exponential Ehrenfest bound would not suffice for the whole volume range.

## 3. Correct quadratic spectral approximation to the true scalar-clock generator

Take a normalized lattice sample of a standard smooth real Gaussian of width √N centered at (n_+,pi/2), carrier exp(i k n). The exact local stencil estimate (as in the prior two-bounce packet, with Gaussian decay controlling tails) gives ||(Theta-w²)u_0||≤C N^(3/2). Cut to the actual positive spectral band |H-w|≤N^eta, eta=11/20, via P_N; its discarded norm is O(N^(1/2-eta))=o(1). Thus Psi_0=P_Nu_0/||P_Nu_0|| is a genuine positive-frequency physical state. The source zero-volume boundary can be treated by taking the sample only on n≥1; all gaussian tail/numerical expansions at that boundary have exponentially small norm.

For propagation over O(log N), the earlier linearized clock generator is inadequate: its band error N^{2eta-1} need not be small. Use instead the exact self-adjoint polynomial

    K_w=w+(Theta-w²)/(2w)-(Theta-w²)²/(8w³).

On P_N, spectral Taylor with remainder yields ||(H-K_w)P_N||≤C N^(3eta-2), hence the true clock and this polynomial's unitary differ on the band by o(1) throughout O(log N) time. The polynomial is taken in the actual unique self-adjoint Theta and has finite bandwidth four; no new physical operator ordering is asserted. Its principal symbol is

    e(n,k)=w+(q-w²)/(2w)-(q-w²)²/(8w³).

On q=w², its first and second derivatives equal those of the actual effective h=√q exactly, so its flow and linearized flow there are precisely the source orbit just analyzed.

We require a quantitative local symbol error for the polynomial, not just for Theta. For a finite-band discrete Weyl symbol theta, its exact square symbol is

    (theta#theta)(n,k)=sum_{j,l}
         theta_j(n-l/2) theta_l(n+j/2) exp(i(j+l)k).

Expand the shifted coefficients to second order. The first-order terms cancel by interchange j,l, and the second-order combination is
(1/4)(theta_nk²-theta_nn theta_kk). The raw third-order remainder has coefficients O(n) since theta_j=O(n²) with derivatives O(n^(2-r)). The true bounded r=theta−q has derivatives O(n^-m), so ordinary-symbol multiplication errors involving it are bounded by O(n²) raw and by O(w²) on the shell neighborhood q=O(w²). In that neighborhood q_nn=O(w²/n²), q_kk=O(n²), q_nk=O(w); hence the second-order product correction also O(w²). Therefore K_w's exact midpoint symbol is e+mathcal R, with:
- raw Fourier coefficients of mathcal R of order O(1), derivatives order O(n^-r), uniformly on cN≤n≤C N^{3/2};
- value mathcal R(n,k_t)=O(1/w) for n in a small adaptive neighborhood of the actual flow center and momentum k_t, since q remains O(w²) there.
This follows by division of the described errors by w³ (plus theta-q in the linear term divided by w). Its action on an adapted slow envelope is thus O(N^-1/2 polynomial-log N) in norm: expand a finite shift to first envelope order (raw coefficient bounded) and midpoint shift to neighboring n, and use the small combined symbol value at k_t. Outside the adapted neighborhood the Gaussian estimates below make every polynomially growing coefficient negligible.

## 4. True discrete Gaussian propagation over the full effective cycle

We provide the actual residual controls, not merely a reference to formal semiclassics. In continuous coordinate y relative to source center n(t), let g_t(y) be the normalized Gaussian evolved by the time-dependent quadratic Schrödinger generator

    Q_t=(1/2)e_nn y² + (1/2)e_nk (y p+p y) +(1/2)e_kk p²,
    p=-i d/dy,

with all derivatives at (n(t),k(t)). Initially it is the usual width √N Gaussian. This quadratic evolution is well-defined by the metaplectic representation; equivalently solve its exact linear canonical Heisenberg equations for y,p, equal to the source variational flow above. Since that symplectic flow and inverse in the adaptive scaled coordinates have norm O(log N), every fixed ordered derivative/moment of g_t satisfies

    || y^r p^s g_t ||_2 ≤ C_rs L_t^r L_t^-s (1+log N)^(r+s),

with harmless higher fixed log powers also sufficient. In particular the Gaussian width is between constants L_t/(1+log N) and L_t(1+log N). Outside an adaptive position window |y|≤L_t N^epsilon (any fixed sufficiently small epsilon>0), its gaussian/moment tails and fixed derivatives are superpolynomially small; the same estimates hold for polynomial factors needed below. Since L_t≥c√N, lattice sampling is controlled: for smooth f, sum |f(n)|² differs from its integral by at most 2||f||_2||f'||_2, by summing the fundamental-theorem estimate on unit cells. The corresponding upper bound by C(||f||_2+||f'||_2) for the sampled norm also applies to residuals.

Set the discrete moving state

    w_n(t)=g_t(n-n(t))
        exp(i[k(t)(n-n(t))+S(t)]),
    S'=k n'-e(n(t),k(t)).

Its initial sample normalization differs from one by o(1), uniformly at all later times by the just established derivative control. We evaluate the exact residual for i∂_t−K_w. The zeroth and linear symbol terms cancel by the action phase and Hamilton equations; quadratic terms match Q_t.

Here is the explicit order estimate of the remaining terms. On the adapted neighborhood, from the exact structure of q and the bounds |sin k_t-D|+D≤Cw/n, every fixed relevant combined derivative of e at order m=r+s≥1 satisfies

    |∂_n^r ∂_k^s e| L_t^r L_t^-s ≤ C N^(1-m/2)

for the local k near k_t and n near center, with at most fixed polynomial-log factors in Gaussian moment estimates. To check this bound first for q, note that each adaptive n derivative contributes relative L_t/n=N^-1/2; each adaptive k derivative of sin k relative to the magnitude w/n contributes at most L_t^-1/(w/n)=O(N^-1/2). Higher derivatives of sine multiply smaller or equal powers because n≥cN. The D term and all its n derivatives satisfy the same bounds, since n^(2/3)≤Cw along the whole orbit. Thus weighted derivatives of q at order m are O(N^(2-m/2)). Product rule for the explicit polynomial e proves the displayed estimate. The neighborhood in question has relative position perturbation o(1), with momentum k_t fixed when expanding coefficients; the same bounds hold when estimating their Taylor remainders.

For completeness discrete midpoint Taylor is done to total shift order three, with fourth-order remainder: expand each coefficient e_j(n+j/2) about n and envelope g(y+j) about y. Raw coefficients are O(n⁴/N³), their m-th position derivatives O(n^(4-m)/N³). A fourth total shift remainder with m coefficient derivatives and 4-m envelope derivatives has norm at most

    C (n^(4-m)/N³) L_t^-(4-m) (1+log N)^C
       ≤ C N^-1 (1+log N)^C.

Finite bandwidth makes all shift-displacement constants harmless. For terms of order at most three, sum over j first. The factors j^r e^(ijk_t) are exactly k derivatives of the **combined** symbol e. Its further Taylor expansion about n(t) separates the Weyl constant, linear and quadratic pieces; the latter is precisely the symmetric quadratic Q_t including its midpoint mixed term. Every omitted combined derivative of degree ≥3 is O(N^-1/2) times the indicated Gaussian moment log factors by the displayed adapted derivative bound. The mixed midpoint terms with one position and one momentum derivative are counted as degree two (their commutator factor is consistent with L_t·L_t^-1=1); higher midpoint corrections have degree ≥3. This avoids replacing the sine dispersion by its continuum limit. The same estimates after one envelope derivative justify lattice-sampled norm control. Outside the adaptive window one may smoothly cut off and use the superpolynomial moment tails, because exact finite-band coefficients and their derivatives grow at most polynomially.

Including the mathcal R operator bound from Sec. 3 gives the actual full-interval residual

    ||(i d/dt-K_w) w(t)||_ell²
       ≤ C N^-1/2 (1+log N)^M

for some fixed finite M, uniformly through the stated fixed number of complete cycles. The Gaussian samples are in the true polynomial generator domain (finite-support approximation in graph norm is immediate from their rapid decay and finite-band polynomial growth). Therefore the genuine unitary Duhamel estimate gives norm error at most O(N^-1/2 (log N)^(M+1))=o(1) through O(log N) time.

After the negligible initial positive spectral projection, and the spectral-polynomial approximation on its invariant band established above, this proves that the actual original physical solution exp(-itH)Psi_0 is norm-close to the moving gaussian sample uniformly throughout any **fixed** number of completed alternating cycles as N→∞. No statement for a number of cycles growing arbitrarily with N is made. The use of a time-dependent Gaussian rather than a fixed envelope is what controls the larger adaptive volume width near recollapse.

## 5. Actual physical alternating quantum bounces and recollapses

For every time in this interval the probability in the true physical volume distribution lies, tending to one uniformly, inside any slowly inflated adaptive width around n(t); the core width is O(L_t log N). In particular at the times of the actual source effective orbit's first large bounce, first recollapse, other bounce, second recollapse and return:
- at either bounce, n(t)=N±D0 N^(2/3)+O(N^(1/3)); the physical wavepacket width is O(sqrt(N) log N)=o(N^(2/3)), so the two consecutive quantum bounce-volume distributions are genuinely distinct at their leading asymmetry scale;
- at either recollapse, n(t)=b^-3/4 w^(3/2); the physical width O(N log N) is o(N^(3/2)), giving actual semiclassical recollapse measurement.
- completing the orbit returns near the original bounce. This is true state propagation through the full alternating sequence, not separate preparations at its two extrema. It now independently justifies the original connection-effective two-bounce picture on this specified high-frequency family, at the observable scale resolving the asymmetry.

The observable is the original relational volume at scalar time, and the wavefunction lives in the genuine discrete positive-frequency weighted physical Hilbert space. Statement is probability concentration, not by forcing finite expectation of an unbounded observable without control; the confining model and finite spectral band in fact also give finite moments. We do not extract individual frequency spacings, exact revivals, long-time dispersion bounds for all states or the other quantizations. No new free parameter or phenomenological matter term is introduced. Finite Lean leaves certify source algebra; the explicit operator and Gaussian estimates are analytical, not fully formalized in Lean.
