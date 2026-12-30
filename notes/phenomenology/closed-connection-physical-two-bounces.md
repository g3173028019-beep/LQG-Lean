[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed connection quantization: two distinct genuine physical quantum near-bounce wavepacket dynamics

CP13 established Corichi–Karami [arXiv:1105.3724](https://arxiv.org/pdf/1105.3724), actual symmetric ordered constraint Eqs. (37)–(38) and effective two-bounce Hamiltonian Eq. (45), turning densities (53),(55),(57),(58). The source numerically/analytically discussed two bounces at the effective level and left detailed quantum solutions for future work. Building on `closed-connection-physical-weyl.md` (essential self-adjointness, physical positive-frequency discrete spectrum), this packet constructs exact positive-sector states and proves their true scalar-clock evolution distinguishes the two near-bounce geometries on the correct shrinking clock scale. It does not demonstrate full-cycle alternation/coherent tracking. Companion Lean checks finite turning and clock-remainder identities; the state construction and Duhamel estimates are analytical.

## 1. True operator symbol with quantified local error

Use the original exceptional positive tail v=2,4,... (zero-volume weight removed), n=v/2, inverse-volume B and actual symmetric density-conjugated Theta from the prior packet. This tail is invariant since the outer V factors and vanishing intermediate V=0 remove all zero-crossing edges. The constraint is the unique self-adjoint original operator, semibounded, with positive spectral clock generator H=√Theta_+.

Write constants as in the Weyl packet:

    F(n)²~a n²,  D(n)=d V(n)^-1/3=D0 n^-1/3,
    gamma² J(n)²~b n^(4/3),  b=a gamma² D0²,
    a=4*(2 rho_c L/B_0)>0,
    D0=d (2L)^-1/3, d=lambda sigma>0.

The actual B asymptotics gives F(n)²=a n²(1+O(n^-2)). Let s(k)=sin k with momentum convention chosen so the Hermitian step-two sine S acting on the local sequence exp(i k j) has multiplier sin k (if the action convention is reversed use -k). On a local range n around N≫1 the exact finite-band matrix coefficients of Theta differ from those of the following row-ordered principal expression by O(N):

    q(n,k)=a n²[(s(k)-D0 n^-1/3)²+
                   gamma² D0² n^-2/3].

This bound follows directly from the original ordered source expression: its principal factors have order n², n^(5/3), n^(4/3); replacing neighboring factors by their value at the row induces relative O(n^-1) in the first, hence O(n) absolute, and only smaller errors in the other two. The inverse-volume asymptotic relative error is O(n^-2). The true stencil has bandwidth two in n and coefficients with the expected smooth derivatives on the positive tail. Equivalently the exact factor decomposition in the preceding packet yields F(S-D) plus bounded coefficient errors, whose cross terms are O(N). This local bound does not replace the full operator by a continuum equation.

## 2. Genuine normalized physical states at two distinct volume turning points

Let omega>0 high and N=omega/√a. For epsilon=±1 let k_epsilon be a sine extremum s(k_epsilon)=epsilon, and solve

    q(n_epsilon,k_epsilon)=omega².

At large N this equation has a unique nearby root by strict derivative of n² times the bracket, and expansion of the exact algebraic equation gives

    n_epsilon=N+epsilon D0 N^(2/3)+O(N^(1/3)).

Indeed write n=N(1+x N^-1/3); the first relative order of the left-hand side is 2(x-epsilon D0)N^-1/3, fixing the displayed term. Higher terms are bounded with gamma,D0 fixed. The split between the two source effective bounce volumes is therefore 2D0 N^(2/3)+O(N^(1/3)), small relatively but growing absolutely. These are the actual quantum-symbol turning locations tied to the actual source Eq. (45), not arbitrary direct choices of n.

Choose a fixed smooth compactly supported envelope chi with ∫|chi|²=1 and width L_N=N^(1/2). For each epsilon define a normalized discrete trial vector

    u_epsilon,n = Z_N^-1 L_N^-1/2
        chi((n-n_epsilon)/L_N) exp(i k_epsilon(n-n_epsilon)),
    Z_N→1.

Supports are away from the zero volume and disjoint between the two branches for large N, since their width is O(N^1/2)=o(N^2/3). This trial vector lives in the genuine original counting-measure equivalent of the physical B-weighted space.

The exact local stencil estimate gives

    ||(Theta-omega²)u_epsilon|| ≤ C N^(3/2).

For completeness, on the support the principal row q(n,k_epsilon) differs from omega² by O(N L_N) using derivative O(N). The exact coefficient vs principal row error is O(N). Replacing neighboring envelopes by their central value costs O(N²/L_N) in norm by the smooth compact envelope and bounded shift. These three give the stated bound; no derivative cancellation at the sine extremum is even required for this part.

Set eta=11/20 and let P_N be the **actual** spectral projector of Theta onto positive squared frequencies corresponding to H in [omega-N^eta,omega+N^eta]. On its complement the spectral distance from omega² is ≥c N^(1+eta) for large N (including any finite nonpositive eigenvalues). Spectral theorem gives

    ||(1-P_N)u_epsilon|| ≤ C N^(1/2-eta) = o(1).

Thus Psi_epsilon=P_N u_epsilon/||P_N u_epsilon|| is a genuine normalized positive-frequency physical band state, close to the trial vector. Both exist for all sufficiently high omega. Their overlap tends to zero and their actual positive-volume measurements occur with probability tending to one in two disjoint windows of width O(N^1/2) centered around the displayed n_epsilon. The physical spectral width N^eta is also o(N^2/3), so energy uncertainty cannot wash out the leading separation. This is already a rigorous physical quantum distinction beyond the effective two-density formula.

## 3. Actual scalar-clock propagation through the two near-turns

We now prove true physical dynamics, not just static quasimodes. Define the smooth local Hamiltonian

    E_N(n,k)=q(n,k)/(2omega).

Let n_epsilon(t), k_epsilon(t) solve its canonical Hamilton equations n'=∂_k E_N, k'=-∂_n E_N, initially n_epsilon,k_epsilon. The sign reversal if physical convention is exp(+iH phi) merely sends t→-t; all the symmetric near-bounce statements below are unaffected. On a fixed small t interval near the initial point n∼N, all required rescaled derivatives are bounded, k' is O(1), n' is O(N). At the sine-extremum initial data n'=0, ∂_n E_N=√a (1+O(N^-1/3)), ∂_k² E_N=−√a N(1+O(N^-1/3)), so

    n_epsilon''(0)=a N(1+O(N^-1/3))>0.

The third time derivative is O(N) on a uniform small time interval by rescaling n/N in the smooth finite Hamilton system. Put t=N^-1/6 T with T in any fixed compact interval. Taylor with controlled remainder gives

    n_epsilon(t)
      = N+N^(2/3)[epsilon D0+(a/2)T²]+o(N^(2/3)),

uniformly for bounded T. The O(N|t|³)=O(N^1/2) error is smaller than the separation. For these times the actual trajectories stay in a compact rescaled neighborhood of the bounce, so no exterior/central-domain issue is present.

We match these effective **near-bounce** trajectories by the true quantum unitary, using a short-time wavepacket residual rather than asserting global semiclassical propagation. Let the moving discrete envelope be

    w_n(t)=Z_N^-1 L_N^-1/2 chi((n-n_epsilon(t))/L_N)
        exp(i[k_epsilon(t)(n-n_epsilon(t))+S(t)]),
    S'(t)=k_epsilon(t)n_epsilon'(t)-E_N(n_epsilon(t),k_epsilon(t)),
    S(0)=0.

Take the initial normalization factor Z_N; the shifted Riemann-sum norm stays 1+o(1) uniformly, and no time derivative normalization cost is introduced. This vector is smooth in t and finite support at each time. Its support union on the small interval is finite and away from zero.

Use the true self-adjoint K_N=Theta/(2omega). Direct expansion of each of its finitely many exact shift terms gives

    ||(i∂_t-K_N)w(t)||≤C

uniformly for |t|≤C_T N^-1/6. Here are the individual controls:
- The exact matrix minus the row-ordered principal symbol q is O(N) per coefficient, hence O(1) in K_N on this support.
- Expand its principal envelope shift to first derivative. The symbol's k derivative generates -i ∂_k E_N/L_N times chi', exactly matching the moving envelope through n'=∂_k E_N. Second-envelope-derivative remainder is O(N/L_N²)=O(1) because K_N coefficient scale is N and finite shifts have bounded length.
- Expand the symbol about the moving n_epsilon(t); the linear term ∂_n E_N (n-n_epsilon(t)) matches -k'(n-n_epsilon(t)) from phase differentiation. The constant phase matches by the stated S'. The second n derivative of E_N is O(1/N), so over width L_N its remainder is O(L_N²/N)=O(1). Variation of the k derivative over the envelope has bound O(L_N), multiplied by chi'/L_N gives O(1). All coefficients are smooth on the fixed rescaled positive neighborhood, making constants uniform.
Thus exact Duhamel for K_N gives ||exp(-it K_N)u_epsilon-w(t)||≤C|t|=o(1).

Finally pass from the linearized squared-frequency unitary to the **true** physical clock. On P_N,

    |H - (Theta/(2omega)+omega/2)|
          =(H-omega)²/(2omega)≤ C N^(2eta-1).

This is the exact spectral algebra identity, not a full-space expansion of a square root. The two commuting generators consequently differ in unitary action on the band by norm ≤C |t|N^(2eta-1). With eta=11/20 and t=N^-1/6 T, the exponent 2eta-1-1/6=-1/15<0, making the difference o(1). Projection of the original trial vector cost o(1) from part 2 and is preserved by either unitary. Up to an irrelevant global phase exp(-i omega t/2), the true state exp(-iHt)Psi_epsilon is therefore norm-close to w(t), uniformly on bounded scaled T.

It follows for the actual relational positive-volume observable (measurement in the evolved physical state) that for every fixed tolerance delta>0,

    Prob_Psi_epsilon(t)(
      | (n-N)/N^(2/3) - [epsilon D0+(a/2)T²] | > delta )
        → 0

uniformly for T in compact intervals. This is a true nonperturbative quantum construction on the exact original operator: the two physically distinguishable near-bounce wavepacket trajectories converge to two different parabolas after the scaling that resolves their asymmetry. Each has positive local bounce acceleration, and the leading separation 2D0 remains observable throughout this near-turn interval. No finite matrix diagonalization, assumed local gap theorem or fixed volume cutoff is used.

## Scope

This establishes real positive physical band states and their exact clock evolution near both of the source effective connection-quantization bounce types. It is stronger than merely distinguishing two classical densities or counting two spectral windows. It does not claim that a single packet follows the entire recollapse and alternates between both turns under exact quantum evolution, since the required clock interval grows logarithmically and needs much longer-time control. Nor does it address generic matter or the inverse-triad corrected alternative effective Hamiltonian. The physical model and operator ordering here are precisely the original Eqs. (37)–(38); finite Lean proof is algebraic and the local coherent-packet estimates are explicit analytic bounds.
