[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True principal half-density tail, spectral decay, and finite entropy of the global EPRL Perron equilibrium

The original full external-puncture operator T_all is now proved compact, with common pressure rho_*>0 attained at finitely many genuine reflected half label sectors. Its ordinary parity-rephased transfer Phi_all is a completely positive map on the whole actual countable reflected-half Hilbert-Schmidt algebra (all-puncture-pressure.md). This establishes a new structural physical fact about its actual common-pressure equilibrium: each positive principal HS eigenoperator gives a normal stationary half-state whose genuine spin-label tails are polynomially controlled in the actual spin dimensions and whose full quantum entropy is finite. This constrains the actual global principal state, not just a finite exterior geometric trial vector. It also clarifies a limitation: the result is under the single actual all-h pressure, and the fractional-spin moment bound does not prove all continuum geometric moments finite.

## 1. Exact principal cap tail from the original spin regulator

Let E be the full positive principal spectral projection of the actual global T_all (or its unitary seam rephase). All its nonzero matrix sectors i,j occur only when both reflected diagonal rho_i and rho_j equal rho_* by the actual half-pressure mixed Cauchy comparison. The set I_* of such half labels is finite: already one true vacuum pressure is positive and the original heterogeneous pressure upper decays whenever external total log A grows. Thus every principal vector lives in a finite union of actual h sectors, with each h's fixed complete unbounded cap Hilbert space still included. This does NOT assert a finite physical slice spin support.

At each fixed h in this actual finite set use the true ABSOLUTE slice dimension budget M_m=sum_e floor(log2 d_(m_e)), and P_L retaining M_m<=L with all its physical invariant tags. Let P collectively act by those genuine orthogonal projections on the principal-sector-relevant finite h collection, zero outside it as convenient. Its full fixed-h piece has actual exterior tail

    || T_h-P_{h,L} T_h P_{h,L} || <= C_h (1+L)^B 2^(-L/9)

from the paired-color shell tail and absolute-budget proof. Since the h collection is finite the constant is uniform over it. Every unit principal vector psi has T_all psi=rho_* psi and lies in those sectors, so

    ||(1-P_L) psi|| <= rho_*^(-1) ||(1-P_L) T_all psi||
                     <= C (1+L)^B 2^(-L/9).                 (1)

The second inequality uses the original complete matrix and its true finite-rank endpoint estimate, not an eigenvector calculated after a truncated dynamics. The same bound holds as operator norm ||(1-P_L) E|| over the complete (possibly degenerate) positive principal eigenspace. Thus its actual full slice log-budget probability outside L is at most C(1+L)^(2B) 2^(-2L/9). This proves concentration on finite absolute spin scales at the common original all-h scalar calibration without requiring simplicity, a particular local geometry or any intermediate spin readout. The h values supporting this principal state are finite in number already, while the actual unrestricted slice label tail is now quantified.

## 2. The true stationary Perron state lives on the actual half spaces, with its physical tail inherited

Under the exact countable half algebra vectorization let the actual underlying half Hilbert space be K=direct_sum_s direct_sum_i H_(i,s), and regard a positive principal Hilbert-Schmidt tuple Y as the block-diagonal positive HS operator direct_sum_s Y_s on K, with ||Y||_2=1. Such a Y is obtained from the genuine compact positive-end CP theorem; one may choose the maximal-support positive principal combination as in the preceding peripheral algebra results. Every principal sector lies between half labels in the finite I_*, so Y has support in those half labels although it may be coherent among those actual sectors and have unbounded slice labels. The positive diagonal half-state density

    D = direct_sum_s Y_s²

has Tr D=||Y||_2²=1. On its true support the actual Perron-normalized unital CP map of pointwise-mirror-full-transfer.md has faithfully stationary state omega(X)=Tr(D X), with symmetric KMS pairing as established there. The same support-Douglas normalization construction applies to this countable whole-h map since every actual principal vector belongs to the finite I_* collection but the full actual mixed half amplitudes were retained. No inverse of a possibly compact small-eigenvalue density is assumed bounded. The object D is therefore an actual equilibrium density of the original whole normalized transfer, not an auxiliary density on a geometric projected subspace.

Let Q_L be the real orthogonal half-cap projection, on each surviving half label, onto all ordinary half-slice color/tag states with M_half=sum of the 21 actual half-slice edge dimension logs <=L. These are the fifteen internal slice edges of that disk and the six actual seam edges. The half color h_i is among the fixed finite I_*; its twelve cap invariant tag ranks are bounded by their true fixed equator dimensions. At any physical full cap, its ordinary full 36-slice log budget obeys exactly

    M_full = M_left + M_right - M_seam >= M_left,

since all internal log contributions of the opposite half are nonnegative. Similarly it is at least M_right. Thus under the actual Hilbert-Schmidt vectorization the projection of a principal vector onto rows outside Q_L is a subset of the full physical color projection onto M_full>L. This is an identity of supports in actual spin/tag spaces, not an assumption of independent identical halves. These diagonal spin/color projections commute. Applying (1) to the actual positive principal Y gives

    ||(I-Q_L)Y||_2 <= C (1+L)^B 2^(-L/9).

Since Y is HS self-adjoint, the stationary half-state tail is therefore

    Tr[(I-Q_L)D] = ||(I-Q_L)Y||_2²
                   <= C (1+L)^B1 2^(-2L/9).                 (2)

The trace equality is ordinary Schatten cyclicity with a bounded projection and HS factors. It does not require Q_L to commute with Y; no measurement is applied to construct D.

The actual orthonormal half-cap rank of Q_L is at most

    rank Q_L <= C (1+L)^21 2^L.                              (3)

For fixed half h and log tuple, the number of its actual 21 independent integer spin assignments is at most C times the product of their dyadic dimension bounds, <=C2^L. There are at most polynomially many such log tuples. All twelve physical compact intertwiner ranks are bounded by the fixed half h dimensions, with a constant uniform over the finite label collection I_*. The six true common seam labels occur once in a half-state count; this does not duplicate them as independent spin indices. Degenerate or inadmissible label combinations can only reduce the actual count.

## 3. Polynomial eigenvalue decay of the true stationary density, and finite entropy

Let p_n denote the decreasing nonnegative eigenvalues of the original stationary trace-class D (counting multiplicity and adding zeros if appropriate). For a rank-r orthogonal projection Q, the variational partial-sum bound for a positive compact density says Tr(QD)<=sum_(n<=r) p_n. Equivalently sum_(n>r)p_n<=Tr((I-Q)D). This follows from the actual spectral expansion: the diagonal weights <u_n,Q u_n> lie in [0,1], sum to r, and their largest possible weighted eigenvalue sum is the first r terms. Thus applying (2),(3),

    sum_(n>rank Q_L) p_n <= C (1+L)^B1 2^(-2L/9).

For large n choose L about log2 n minus a fixed logarithmic allowance so rank Q_L<=n/2. Monotonicity then gives p_n<=2/n times that omitted tail, hence

    p_n <= C n^(-11/9) (1+log(2+n))^B2.                     (4)

One can equivalently apply the best finite rank HS approximation theorem to Q_L Y and square its singular values. The two arguments concern the actual true stationary operator Y², not dephased or model geometric probability eigenvalues. The finite fixed-h collection and rho_* for this CP eigenoperator assure the constants can be chosen uniform over all normalized positive principal choices. Formula (4) in particular implies the real stationary D belongs to Schatten q for every positive q>9/11, including q<1:

    Tr D^q = sum_n p_n^q < infinity,    q>9/11.

Thus its genuine von Neumann entropy is finite (e.g. fix q in (9/11,1), use -x log x <= C_q x^q on [0,1]), and standard Rényi entropies for all q>9/11, q!=1, are finite. For q>1 finiteness is also immediate from trace one. This does not give a computed entropy value or the existence/uniqueness of a preferred principal state; it rigorously excludes an infinite entropy of this global pressure-normalized stationary half density due merely to its unrestricted spin-label support.

## 4. Finite actual fractional spin moments, but not an unproved linear area expectation

Let K be the genuine half color log-budget observable diagonal in the original orthonormal physical half-spin/tag basis, taking value sum of the 21 actual floor(log2 d_j) logs. The positive density D makes its spectral distribution a probability measure; from (2),

    Prob_D[K>L] <= C (1+L)^B1 2^(-2L/9).

Consequently for every 0<alpha<2/9, the actual moment Tr(D 2^(alpha K)) is finite by summing the scalar probability at each integer L against 2^(alpha L); the given geometric tail absorbs the fixed polynomial. In particular the real product of spin dimensions raised to this power has finite moment, since prod_(21 half edges) d_j^alpha <= 2^(21 alpha) 2^(alpha K). Any one edge's corresponding fractional dimension moment is also finite. Its ordinary logarithmic spin moments of any fixed polynomial order are finite. The external h labels of this global principal state have the already finite support, so moments of them pose no issue.

Ordinary area, volume and higher metric observables can grow much faster than these fractional spin moments. We do NOT infer finite linear area or full geometric moment control, and certainly not an actual continuum field state. Gauge/tag degeneracies in the real half graph are included in the bound, not assumed absent. These are properties of the actual stationary quantum half-state at the single common all-h calibration; separately pressure-normalized high-h sectors may have different tails and their genuine principal geometry remains unresolved. The finite common-pressure h support and (1)-(4) provide an exact mathematical state localization statement without postulating any classical or geometric dominant saddle.

## 5. Verification scope

PerronHalfDensityTail.lean checks the finite sorted tail averaging nucleus used for eigenvalue decay and cleared exponent. The actual cap regulator, genuine physical half projection, full CP Perron support and normal stationarity are proven in the cited original-project modules/notes. The Ky Fan/positive operator argument, true half-state trace and entropy/moment estimates are derived above from the actual full map. No alternative model, dephasing approximation of D, speculative principal geometry, full numerical integral or literature correction is used.
