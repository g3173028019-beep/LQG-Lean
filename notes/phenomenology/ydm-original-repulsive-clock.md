[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonperturbative mLQC-II: the actual fourth-order tape is a repulsive Liouville Hamiltonian

Use the Yang–Ding–Ma choice in [Kowalczyk–Pawłowski, arXiv:2212.12527v1](https://arxiv.org/abs/2212.12527), the chosen epsilon-zero reflection-even mLQC-II sector **v=2n**, n≥1 (not the strict-Thiemann 4n sector). Positive clock H=Θ/(12πGℏ²) and τ=√(12πG)φ. Result: a direct exact unitary onto a repulsive Liouville operator with full, purely absolutely continuous simple positive spectrum and no negative or zero spectrum, no remote-wall choice and no extraneous exponentially growing gravitational mode. This gives a new exact spectral construction for the positive quantum equation (39)/(44), rather than inferring normalization from asymptotic orthogonality. The model's actual clock dynamics differs substantially from mLQC-I's negative exponential and arbitrary far boundary.

## 1. A source sign audit which must precede the quantum claims

The preprint's Eq.(7) makes N̂ a unit shift in v; its Eq.(28)'s recurrence and following text use v=2n, although the text just above says spacing 4. The genuine shifts of Eq.(27) are 2 and 4, hence the sector used here is the one in Eq.(28). At this spacing, Eq.(39)'s positive differential expression is
    −p(b)∂_b²−p'(b)∂_b/2,
    p(b)=4 sin²(b/2)(1+g sin²(b/2))=(1−cos b)(2+g−g cos b),   g=γ².
The symbol p∼b² near b=0 gives the conventional WDW normalization. The corresponding symmetric finite rows in unweighted n-tape are
    H_(n,n+d)= c_d |n+d/2|√(|n||n+d|),
    c₀=2+3g/2, c_(±1)=−(1+g), c_(±2)=g/4 .
One can check the full interior row by applying −p∂²−p'∂/2 to a harmonic: its outgoing index m from input n has c_(m−n) n(n+m)/2, before replacing the physical √n norm. The crossing of n=−1 to +1 has zero midpoint, so each integer sign arm decouples exactly, as does zero. Use the parity-paired normalized basis.

The literal printed Eq.(27) in arXiv v1, normalized by 12πGℏ² and putting v=2n, instead has c₀=−(8+6g), c₁=+4(1+g), c₂=−g, i.e. **minus four times** these rows. The discrepancy is already present in the source PDF §III.A Eq.(3.2), not a rendering error. Eq.(28), if expanded back as an eigenvalue equation with signed f's, also has the opposite relative energy sign. Thus we explicitly choose the paper's Eq.(39)/(44) normalized positive clock, equivalently using prefactor +3πGℏ²g/4 instead of −3πGℏ²g in Eq.(27); this produces the positive dispersion used in its dynamical analysis and is consistent with the effective positive density of [Yang–Ding–Ma 2009](https://arxiv.org/abs/0904.4379) and [the stability study](https://arxiv.org/html/1901.01279). The intended positive model is not overturned. The following proof shows the literal alternative is nonpositive and cannot carry any ordinary nonzero real scalar-clock momentum, rather than silently mixing its sign with the paper's bounce. We have verified the cited preprint only, not the inaccessible 2023 journal typesetting. The same precursor thesis 2112.07786 Eq.(3.7) prints the negative prefactor. This is a source normalization audit, not a claim to disprove LQG.

## 2. Actual integer-arm algebra, including both bottom rows

Put N e_n=n e_n, K₊e_n=√(n(n+1))e_(n+1), K₋e_n=√(n(n−1))e_(n−1) (the n=1 lower term is precisely zero), L=(K₊−K₋)/2, J=N−(K₊+K₋)/2. The defining symmetric H has the **exact** finite-core identity
    H=−L²+(1+g)J².
Indeed L² diagonal is −n²/2, J² diagonal 3n²/2, the nearest J² coefficient −(n+1/2)√(n(n+1)), both square second-step coefficients +(n+1)√(n(n+2))/4. The identity follows including the first row; no boundary counterterm and no change of Hilbert norm. This makes the normalized H nonnegative. Put A=1+g.

In the integer Laguerre chart previously derived for the strict-Thiemann reference (tr-laguerre-liouville.md, tr-positive-clock-windows.md), use the sign convention
    η_n(t)=2 y e^(−y)L¹_(n−1)(2y)/√n,   y=e^t .
The map from the normalized parity-paired tape to L²(ℝ,dt) is unitary by Laguerre completeness (weighted polynomial closure, not an asymptotic correspondence). Direct Laguerre differentiation gives L=∂_t, J=e^t on the finite tape. Hence actual YDM H becomes
    H_A = −∂_t²+A e^(2t),
a smooth repulsive potential on the **whole real line**. Two limit-point endpoints follow, for example by the Bessel solutions at nonreal energy and positive square root order: at t→−∞ only one of exp(±√(−z)t) is L²; at t→+∞ only the K mode is L². The intersection of the original L² and J² graph domains has the finite tape as a common core, by the two annular lattice cutoff double-commutator estimates in tr-two-arm-physical-scattering.md. Any C_c∞ function of t lies in that common graph domain, and the H_A graph norm is bounded by the sum of the two graph norms. Conversely the finite Laguerre tapes are themselves in the self-adjoint differential domain, with their rapid right tails and left e^t behavior. This proves that the closure of the ORIGINAL finite-tape H is the unique repulsive differential SA operator; no arbitrary extension has been introduced.

Apply the classical [Kontorovich–Lebedev transform, DLMF §10.43(v)](https://dlmf.nist.gov/10.43#v) with measure dy/y=dt, argument √A y. Its unitary dk kernel
    ϕ_k(t)=√(2k sinh(πk))/π · K_(ik)(√A e^t),    k>0
diagonalizes H_A as multiplication by k² (Bessel equation; smooth compact inputs are an operator core). This establishes the actual spectral type and multiplicity, including absence of any zero/negative state, with no stationary-phase assumption about deficiency functions. The physical positive scalar clock is precisely multiplication by k, unitary exp(−iτ k). The exponentially growing recurrence root outside unity cannot belong to a physical spectral solution. In particular the literal Eq.(27), being −4H_A, has no positive spectral part except a removed decoupled zero; no positive massless scalar clock arises from that literal sign.

## 3. Exact energy-preserving equivalence and the non-equivalent volume

There is moreover a simple **exact** dilation relating mLQC-II in this sector to the standard solvable integer-arm operator. Let s=(log A)/2 and U_s f(t)=f(t+s), i.e. the unitary generated by the actual finite tridiagonal L. Then
    H_A=U_s H_1 U_s*,   exp(−iτ√H_A)=U_s exp(−iτ√H_1) U_s* .
Here H_1=−L²+J² is the usual three-diagonal solvable LQC normalized positive tape operator (label n corresponds to mainstream v=4n, whereas YDM uses v=2n). This exact equivalence does not imply that the two physical volumes agree. Define C=(K₊+K₋)/2 and B=N+C. The actual commutators are [L,J]=J, [L,B]=−B, likewise at n=1. In the chart B=−∂_t(e^(−t)∂_t), as follows from the Laguerre differential equation; then
    N=(J+B)/2,       U_s* N U_s=(e^(−s)J+e^s B)/2.
These are equalities of positive closed forms: finite Laguerre tapes are a common form core for J and B (both first-order Jacobi self-adjoint on finite sequences by Carleman, the sum gives N there); alternatively close the equality of their positive form sum using the finite N truncation as a core, then the Friedrichs representation. U_s preserves the summed form domain by the comparable positive coefficients. Thus, for EVERY state with a finite mean volume in either matched theory at any selected scalar time,
    A^(−1/2) <N>_(standard) ≤ <N>_(YDM) ≤ A^(1/2)<N>_(standard) .
Finite mean at that time holds simultaneously in both; if infinite in one it is infinite in the other. In the original physical volumes there is an additional exact factor of 1/2 (YDM lattice step 2 instead of standard step 4, same volume unit α), so the bound is on V_YDM/V_LQC between 1/(2√A) and √A/2. This transfers under the full scalar dynamics for all matched states, not merely at a hand-selected effective trajectory. Nontrivial fluctuations of the actual volume still distinguish the theories.

The new stock leaf YDMRepulsiveClock checks the complete row and symbol algebra, recurrence factorization, literal-sign mismatch and affine/effective algebra. KL spectral inversion, essential self-adjointness and form-domain comparison are mathematical arguments. No full-field theory or arbitrary factor-ordering claim.
