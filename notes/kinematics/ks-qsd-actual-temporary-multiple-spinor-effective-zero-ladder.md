[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual multiple-open-spinor temporary AL volume: effective old-zero ladder

This strengthens the previous near-zero estimate on the ACTUAL temporary open-spin carriers of ordinary QSD, including the fixed bounded larger open spin that can occur in the nested Lorentzian word. In contrast with the single-spinor word, a larger temporary carrier may have several old zero branches, and those branches are not automatically exact zeros of the real temporary volume. The leading correction is a finite explicit signed Schur matrix with only nearest-neighbor entries between even first-three defects. This gives the leading fractional-volume operator of this real cluster, not a conjectural replacement of it by zero or a regular-volume formula.

## Uniform effective compression independent of large high-spectrum norm

Use the actual multiplicity space with fixed current ray spins and total open g, as in KSQSDTemporaryNearStretched and KSQSDTemporaryZeroCluster. Write Q=A+E, A=4q012, E=T·G, P=ker A, R=I−P. The preceding exact angular selection theorem gives PEP=0, and the true Heron relative gap gives A_R invertible with ||A_R^-1||≤1/Δ for Δ≥c j². The actual angular norm estimate gives e=||E||≤C_g j^(3/2)√(D0+g+2); hence e/Δ→0 for sublinear defects. Empty P needs no cluster. All below hold for any nonempty P and large enough j.

Let P' be the actual Q spectral projection for |λ|<Δ/2. It has rank P. The resolvent identity on the circle |z|=Δ/2 gives ||P'−P||≤C e/Δ: its contour length is πΔ, both resolvent norms are O(1/Δ) for e<Δ/4, and the numerator is e. Thus the true cluster is the graph of a map B:P→R with ||B||≤C e/Δ. In block form use F=E_RP, C=E_PR=F*, and E_R=E_RR. The invariant graph equation is exactly

    A_R B+E_R B+F=B C B.

Writing B0=−A_R^-1 F, the graph equation gives

    B−B0 = A_R^-1(B C B−E_R B),
    ||B−B0||≤C e²/Δ².

This is not an expansion of any unknown inverse at a zero eigenvalue. The inverse is exclusively on the old genuine gapped nonzero complement.

The canonical isometry U=(P+B)(I+B*B)^(-1/2) identifies the true low cluster with its old zero branch space. Put M=(I+B*B)^(-1/2). The exact compression is

    U*QU=M[C B+B*F+B*(A_R+E_R)B]M
         =M[(I+B*B) C B]M.

The second equality is the invariant graph equation, so we do NOT incur a bound involving ||A_R||, which can grow with the number of genuine angular levels. The norm of CB is O(e²/Δ); ||M−I||=O(e²/Δ²). Consequently

    L=−E_PR A_R^-1 E_RP,
    ||U* Q U−L||≤C e³/Δ².

L is genuinely Hermitian. With the actual scales, the signed cubic error is O_g(j^(1/2)(D0+g+2)^(3/2)), strictly smaller than the general cluster scale j(D0+g+2). An arbitrary perturbation in the full high-spectrum norm is not being silently discarded.

## Actual second-order matrix is a small even-defect ladder

The old zero branch is unique for each admissible even D_L; choose its real normalized multiplicity eigenvector z_D in the conventional real coupled magnetic basis. In that basis A and E are imaginary antisymmetric Hermitian matrices. Thus the old P and R are real, A_R^-1 is imaginary antisymmetric Hermitian, and L is again imaginary antisymmetric Hermitian (three imaginary factors and Hermiticity). Its diagonal is exactly zero.

The original T·G carries first-three angular rank one. A first wing F can change D by at most one; A_R^-1 is block-diagonal in D, because A=4q012 commutes with the first-three total spin. The second wing changes D by at most one again. For distinct even D and D', the only possible connection is therefore D'=D±2. In particular, for D' = D+2 all nonzero intermediate contributions are from the actual odd defect D+1, where the old cubic has NO zero branch. The unique leading nearest-neighbor coefficient is computable directly as

    L[D+2,D] = −⟨z_(D+2), E P_(D+1)
                        (A_(D+1))^-1 P_(D+1) E z_D⟩.

This expression retains the full real temporary recoupling coefficients, not just the closed invariant four-leg volume. The dimension of L is bounded by the number of even integers in the allowed finite interval D0±g; it does not grow with D0. For g=1 and three admissible first-three labels, there can be at most two old zero branches. If there are two, their effective signed spectrum is ±|L[D+2,D]|, and sqrt|L| on that two-dimensional cluster is exactly √|L[D+2,D]| times the identity. If there is only one, parity keeps the actual isolated cluster at zero just as in the single-spinor case. For larger bounded g, conjugating individual real-basis phases can make the nearest-neighbor signed matrix real symmetric with zero diagonal; usual finite tridiagonal spectral methods apply. No claim that every allowed link is nonzero is being made. A link that vanishes at second order must retain the higher-order remainder.

## Controlled fractional volume actually used in the nested word

The scalar function f(x)=sqrt|x| has dimension-independent operator 1/2-Hölder continuity on finite self-adjoint matrices. For clarity, the result follows directly from the convergent cosine integral
f(x)=c∫_0^∞(1−cos(tx)) t^(-3/2)dt: the difference of the cosine matrices is at most min(2,t||X−Y||) by unitary Duhamel. Splitting at t=1/||X−Y|| proves ||f(X)−f(Y)||≤C||X−Y||^(1/2), also when X−Y=0.

Since U maps onto the exact invariant spectral cluster, its fractional-volume compression is exactly f(U*QU). The actual near-zero piece therefore obeys

    || U* V_temp U − c_V eta^(3/2) sqrt|L| ||
      ≤ C eta^(3/2) e^(3/2)/Δ
      ≤ C_g eta^(3/2) j^(1/4)(D0+g+2)^(3/4),

while ||sqrt|L|||≤C_g √(j(D0+g+2)). The error relative to that natural cluster scale is O(((D0+g+2)/j)^(1/4)), tending to zero for all sublinear defects. The ratio is to the natural upper scale, not an eigenvalue-by-eigenvalue relative error at a vanishing effective coefficient.

Equivalently on the original actual temporary carrier, the exact low spectral piece U f(U* Q U) U* differs from U sqrt|L| U* by the displayed bound. Replacing U by the old zero-sector inclusion in this **low** piece costs only O(e/Δ)||sqrt|L|||, smaller still. The high spectral piece remains the smooth f(A+E) of the earlier argument: choose it to vanish on the entire low cluster and equal sqrt|x| on the actual separated high spectra after rescaling. Its ordinary Taylor expansion is legitimate, and the extra effective low piece is exactly what must be added for genuine multiple-spinor insertions. Thus this is a controlled composite low/high expansion for the actual temporary volume of QSD, without imposing a low-volume cutoff.

For fixed defect and bounded g, the leading LOW contribution is O(eta^(3/2)√j), precisely the order of the high/zero off-diagonal difference established for the genuine ordinary Euclidean commutator. Dropping the low part in a nested Lorentzian difference can therefore lose a leading term. Computing the actual neighboring coefficients and propagating all such temporary operators through the original multiword commutators are still required for a full near-stretched Lorentzian estimate; no Euclidean-only trajectory is presented as the full QSD evolution.

The companion Lean leaf checks the exact invariant graph algebra, the compression cancellation and the selection-ladder arithmetic, using a general ring and integer/natural steps. The actual finite-dimensional spectral perturbation, imaginary antisymmetry, fractional-volume bound and physical interpretation are established analytically above, not as kernel-verified Hilbert functional calculus.

