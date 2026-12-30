[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed LQC: uniform exponentially accurate bounce/recollapse confinement for the actual physical spectral band

CP13 original APSV k=1 model (arXiv:gr-qc/0612104v2 Eq. 2.31); follows `closed-lqc-physical-weyl.md` and `closed-lqc-effective-period.md`. This is an infinite-dimensional, nonperturbative over-all-states theorem for the actual positive-frequency clock dynamics, not a finite truncation or effective approximation. The companion Lean checks exact Agmon edge algebra; the tail estimates are analytic.

Use the original physical scalar-clock generator H=√Theta after exact weighted-density conjugation, in one fixed orientation-symmetric superselection sector. At large |v| let n=|v|/4, with lattice step one on each tail. The operator has actual quadratic form

    q[u]=sum_edges a_j |u_{j+1}-u_j|² + sum_j W_j |u_j|²,
    a_j=a n²(1+O(n^-1)), W_j=b n^{4/3}(1+O(n^-2/3)),
    a=12 pi G, b=4^{4/3}pi G ell0² gamma²/(3K^{4/3}).

This is the exact transformed form explained in the Weyl packet. There are only finitely many non-asymptotic central sites; a cut may separate two tails if necessary. W is bounded below and confining. The source's positive selfadjoint realization has the physical pure point spectrum and finite energy ranks N(omega)=O(omega log omega). On the source's approximation-free quantum theory the clock evolution is exp(i H phi), and multiplication by |v| at a reference time defines the volume Dirac observable at arbitrary scalar time by that unitary conjugation.

For any fixed 0<delta<1 and high-frequency band [omega_-,omega_+] with both ends large, the **actual** physical states with spectral support in this band obey uniformly in scalar clock phi

    Prob(n < (1-delta) omega_-/(2√a))
      ≤ C exp(-c omega_-),

    Prob(n > (1+delta) b^-3/4 omega_+^{3/2})
      ≤ C exp(-c omega_+),

where constants depend on fixed delta and operator parameters, not on the state or scalar time. The thresholds agree with the leading effective bounce/recollapse from the actual source Hamiltonian, rather than simply proving some arbitrary lower/upper scale. The estimates hold for every normalized band state, including entangled orientations within the allowed sector and noncoherent superpositions.

## 1. Low-volume quantum forbidden region: finite propagation of the *constraint operator*, not of the clock Hamiltonian

Let Q_N be multiplication by 1_{n≤N} and P_{≥w}=1_{[w,infinity)}(H). P_{≥w} Theta^k has spectrum bounded below in norm by w^{2k} on the high-frequency range. For the finite-dimensional range of Q_N, the original Jacobi operator and every integer power are defined, and

    ||P_{≥w} Q_N|| ≤ w^{-2k} ||Theta^k Q_N||.

Proof: for any vector f in range Q_N, its spectral decomposition gives w^{2k}||P_{≥w}f||≤||Theta^k P_{≥w}f||≤||Theta^k f||. Take supremum. The actual Θ is nearest-neighbor, so Θ^j Q_N is supported on n≤N+j (central labels cause at most a fixed harmless offset). Its large-n absolute row sums are

    |diagonal|+|left off diagonal|+|right off diagonal|
      = 2(a_{j-1}+a_j)+W_j
      =4a n²(1+o(1)).

All coefficients are real here, and W positive on the asymptotic tail. On any subspace with support n≤R, the operator norm of Θ to support n≤R+1 is bounded by the maximum absolute row/column sum on that enlarged support, by the elementary Schur test. The finite center's row sums are fixed. Uniformly for increasing R this yields an upper bound (4a+o(1))(R+O(1))².

Set N=(1-delta)w/(2√a) and k=floor(delta w/(4√a)), so throughout the powers N+j≤(1-delta/2)w/(2√a). For all sufficiently large w the above true row bound is ≤q_delta w² with some constant q_delta<1. Multiplying the k bounds gives

    ||P_{≥w}Q_N||≤ q_delta^k ≤ C exp(-c_delta w).

Taking adjoints gives identical norm for Q_N P_{≥w}. Thus any actual state with frequencies at least w has exponentially small probability below (1-delta)w/(2√a), and so does its clock-evolved state, because evolution commutes with P_{≥w}. No nonexistent finite propagation for sqrt(Theta) is required. This is a true spectral band lower-volume barrier and captures the *discrete* kinetic maximum 4a n²; the WDW kinetic operator has no analogous bounded local dispersion.

## 2. High-volume quantum forbidden region: original energy form and discrete exponential Agmon transform

Fix w=omega_+ and define the asymptotic curvature turning point R_w=b^-3/4 w^{3/2}. Let N_0=(1+delta/2)R_w, N_1=(1+delta)R_w rounded safely along each outward tail. At n≥N_0, for all large w, W_n−lambda²≥c_delta n^{4/3} for every actual eigenfrequency lambda≤w, because W_n/n^{4/3}→b and the margin is fixed.

Take any normalized eigenstate Θu=lambda²u. On a selected tail choose real weight

    f(n)=0 for n below N_0,
    f(n)=min(exp[sigma(n^{2/3}−N_0^{2/3})], M) for n≥N_0,

with M≥1 finite. (A one-edge rounding transition at N_0 is harmless.) The bounded function f is a legitimate form-domain multiplier: away from the transition, its neighboring differences satisfy a_n(Δf)²≤C_sigma n^{4/3} f(n)², and f bounded, while the actual form-domain norm controls sum n^{4/3}|u_n|². Thus fu and f²u are in the form domain, including the finite transition; use f²u as the eigen-equation test vector.

The exact real-component edge identity (and its imaginary counterpart, checked algebraically) gives

    q[fu]-lambda²||fu||²
       =sum_edges a_j (f_{j+1}-f_j)² Re(bar u_j u_{j+1}).

For n≥N_0 away from the transition, f ratio is bounded by exp(C sigma n^-1/3), even for the truncated weight. By the mean value theorem and the elementary 2|xy|≤|x|²+|y|², that edge contribution in absolute value is bounded by

    C sigma² n^{4/3} ( |f_j u_j|²+|f_{j+1}u_{j+1}|² ).

Here the power comes from a_j~a n² and the squared exponential difference O(sigma² n^-2/3); it is precisely the actual curvature order. The single transition edge with f=0/1 costs ≤C N_0² ||u||²≤C w³, independent of M. On the left-hand side discard the nonnegative kinetic form and use W−lambda²≥c_delta n^{4/3} on the support of f. Choose sigma>0 small enough depending on delta and a,b to absorb all tail edge costs, then

    sum_{n≥N_0} n^{4/3} |f(n) u_n|² ≤ C_delta w³

uniformly in M and lambda≤w. Let M→infinity by monotone convergence. On n≥N_1 the exponential weight is at least exp[sigma(N_1^{2/3}−N_0^{2/3})], where

    N_1^{2/3}−N_0^{2/3}
        = b^-1/2 w [(1+delta)^{2/3}−(1+delta/2)^{2/3}]+O(1).

Hence the squared norm beyond N_1 of any normalized eigenstate of frequency ≤w is bounded by C w exp(-c_delta w). Repeat on each tail, sum at most two. The operator on the entire actual low-frequency range is bounded by its Hilbert-Schmidt norm:

    ||1_{n≥N_1} P_{≤w}||²
      ≤ sum_{lambda_j≤w} ||1_{n≥N_1}u_j||²
      ≤ C w² log w exp(-c_delta w) ≤ C' exp(-c'_delta w),

by the genuine physical count from the Weyl packet. The estimate therefore holds on every actual state in this spectral range, not only individual eigenvectors. Clock evolution preserves the range.

The same proof gives all positive polynomial moments of the forbidden tail, with exponential suppression, since any fixed power of n is dominated by a smaller exponential exp(sigma(n^{2/3}−N_0^{2/3})) and the polynomial prefactor in w can be absorbed. In particular physical volume and variance are well-defined on finite energy bands and uniformly bounded at all scalar times.

## 3. Physical meaning and scope

For a large-frequency narrow band, omega_+/omega_-→1, every normalized exact physical band state remains, up to exponential probability, in the actual effective turning interval with arbitrary fixed fractional margins. This proves genuine nonperturbative volume exclusion of the deep sub-bounce region and of the deep super-recollapse region from the original quantum operator, at *all* scalar times, not by matching a trajectory of a trial coherent state. It supplies independent physical content behind the phase-space cutoff scales that led to the Weyl/asymptotic period result.

It does not prove that every state follows a bounce/recollapse orbit. Eigenstates are time-independent in their probability distribution; the theorem gives allowed support/turning exclusion, not transport of a particular semiclassical packet between the endpoints. It likewise does not prove an exact common clock period, the GR continuum, or nonlinear coupling to matter beyond the source massless clock. The latter would require additional dynamics.

A useful direct corollary: on a fixed finite physical band, pure point clock evolution is a finite sum of phases, so expectation values of volume and its moments are genuinely almost periodic; recurrence times may depend on the state and can be very long. There cannot exist a single exact nonzero period for all physical states in this sector, because that would put their frequencies in an affine arithmetic lattice of bounded density, contradicting the established N(w)~s alpha w log w. This is compatible with the numerical approximate period of a narrowly localized semiclassical packet and does not refute it.
