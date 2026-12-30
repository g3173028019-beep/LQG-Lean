[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Polynomial actual positive-spectrum self weight of each regular geometric endpoint and a sharper common cross-spectrum floor

Work with the same genuine full compact self-adjoint contraction S=T_h/rho, unitary rephased to its whole reflected CP map. Use any actual positive unit Hilbert-Schmidt source X and target Y with genuine direct one-band overlap

    <Y,S X> >= r >0, r<=1.

This includes the actual specified mirrored regular Lorentzian causal curved LS endpoints of causal-mirror-full-asymptotic.md. For their ordinary full nonzero direct transition at magnitude Theta(J^-141), the new true whole pressure bound of radial-cross-shell-pressure.md permits r of order J^-134-epsilon/polylog at the actual stated fixed gamma. All inner depths of S remain the original entirely unobserved color, radial and shape sums, no selected Kraus or repeatedly measured sector.

These results supply a polynomial lower on the positive spectral projection weight of EACH actual geometric endpoint at an explicit relative scale, an unconditional positive adjacent self-return at all deeper scales, and a significantly sharper positive COMMON cross-spectrum weight floor. They are not claims that a specified geometry occupies the positive principal or order-one near-principal spectrum. They apply also to other positive physical endpoints with an independently established direct overlap r.

## 1. Polynomial positive spectral occupancy of each true endpoint, not just a signed cross measure

Let U be either genuine endpoint X or Y. Self-adjointness and Cauchy-Schwarz of the actual direct overlap give ||S U||>=r for both choices. Its true spectral self measure mu_U on [-1,1] is a probability measure since ||U||_2=1. Thus

    M_2 = integral lambda² dmu_U = ||S U||² >= r².

By convexity of x^(3/2) on nonnegative x, the genuine absolute cubic moment obeys

    M_3_abs = integral |lambda|³ dmu_U >= (M_2)^(3/2) >= r³.

The actual third-depth amplitude <U,S³ U> is NONNEGATIVE: the complete unmeasured S³ is CP in its rephased genuine Hilbert-Schmidt representation and U is positive therein. This is not a PSD Hilbert spectrum assumption. If M_3^+/- are the positive and negative absolute cubic contributions, the odd moment gives M_3^-<=M_3^+, and their sum is at least r³. Hence

    integral_(lambda>0) lambda³ dmu_U >= r³/2.                 (1)

Set the actual positive spectral projection E=1_(S>=r/2). The remaining positive window 0<lambda<r/2 can contribute at most (r/2)^3 to (1), since the ENTIRE self measure has mass one. On the retained positive spectrum lambda³<=1. Therefore the actual physical positive spectral projector has

    ||E X||² >= 3 r³/8,       ||E Y||² >= 3 r³/8.             (2)

This lower is POLYNOMIAL in the true direct overlap rather than an exponential-in-1/r bound. It concerns the complete positive spectrum of the original operator and the EXACT regular geometric prepared endpoint vectors in its original Hilbert space, not an eigenmode of a finite geometric compression or a source-weighted modified dynamics. The two endpoint lower bounds do not need to occur in the same eigenvalue, so (2) does not disguise a common cross-eigenspace claim. Principal occupancy is distinct: the threshold r/2 can be very small, and neither (2) nor the new absolute pressure bound identifies the genuine top rho with a geometric-mode rate.

## 2. True positive adjacent self-return at every deeper pair of depths

For every k>=1 the original adjacent even/odd depth response at endpoint U is

    A_U(k) = <U,(S^(2k)+S^(2k+1))/2 U>
           = integral lambda^(2k) (1+lambda)/2 dmu_U.

The spectral multiplier is nonnegative on the entire signed spectrum. On positive lambda it is at least lambda^(2k)/2. Let lambda_+=max(lambda,0). For k>=2, convexity of x^(2k/3) (exponent >=1) and (1) give on the TRUE self probability measure

    integral lambda_+^(2k) dmu_U
       >= (integral lambda_+³ dmu_U)^(2k/3)
       >= 2^(-2k/3) r^(2k).

Consequently

    A_X(k), A_Y(k) >= 2^(-1-2k/3) r^(2k)     (k>=2).          (3)

At k=1, lambda_+²>=lambda_+³ gives A_U(1)>=r³/4. This is a fixed guaranteed ordinary unmeasured adjacent self-return lower for ALL these integer layer pairs: their actual mean is positive, so at least one of the true two individual physical self-return amplitudes meets this floor. Unlike a lower for only the even moments, it retains the absolute control after removal of the exactly negative-peripheral alternating mode by the adjacent-depth factor. It is not a repeated self-projection or post-selection. The conservative magnitude still decays rapidly at growing J/depth and is not a uniform continuum-fidelity assertion.

## 3. Stronger actual common positive cross-spectrum weight: endpoint Chebyshev, not the old binomial degree 1/r

Let nu be the REAL SIGNED actual cross spectral measure <Y,E_lambda X>. It has total variation <=1 by orthogonality/Cauchy-Schwarz of the genuine spectral projections, and all its ordinary moments s_j=<Y,S^j X> are nonnegative by the whole actual CP property. We know s_1>=r. The prior binomial argument expounded in unmeasured-cross-depth-window.md used degree ceil(8/r) to prove some positive common cross variation. It can be strengthened by a positive-coefficient polynomial whose derivative at the appropriate endpoint is quadratic in its degree.

Choose n=ceil(2/sqrt r), so 2/sqrt r<=n<=3/sqrt r for 0<r<=1. Let P_n(lambda)=T_n(1+2 lambda) where T_n is the ordinary real Chebyshev polynomial of the first kind. Every coefficient of P_n in powers of lambda is NONNEGATIVE. To see this explicitly expand T_n(1+t)=sum_{j=0}^n a_j t^j. The standard Chebyshev differential equation follows by differentiating T_n(cos theta)=cos(n theta), or equivalently by the polynomial identity on that open interval. Expanding (1-x²)T_n''-x T_n'+n² T_n=0 at x=1 gives the exact recurrence

    (j+1)(2j+1) a_(j+1)=(n²-j²) a_j,     a_0=1.

All a_j are consequently positive for j<=n, and a_1=n². Substitution t=2 lambda proves the claim, with actual coefficient of lambda equal to 2n². Since all the genuine unmarked moments s_j are nonnegative,

    <Y,P_n(S) X> >= 2n² r >= 8.                              (4)

This is a comparison involving the actual finite sum of whole unmeasured band powers; no polynomial is substituted as the physical dynamics. Put q=r/16. On lambda in [-1,0], |P_n(lambda)|<=1 by the exact Chebyshev bound on [-1,1]. For 0<=lambda<q, T_n(1+2 lambda)=cosh(n arcosh(1+2 lambda)), and arcosh(1+2 q)<=2 sqrt q from cosh t>=1+t²/2. Hence |P_n(lambda)|<=cosh(2n sqrt q)<=cosh(3/2)<3. The contribution to (4) of the ENTIRE lambda<q signed spectral window, including all negative eigenvalues, has absolute value <3 since the true nu has total variation at most one. The actual high positive cross window therefore contributes at least 5.

For lambda in [q,1], the polynomial is nonnegative and is at most T_n(3)=( (3+2 sqrt2)^n+(3-2 sqrt2)^n )/2 <=6^n. Negative signed cross coefficients only decrease its integral there. Thus its positive grouped cross variation at the true common positive spectrum obeys

    sum_(lambda>=r/16, nu_lambda>0) nu_lambda
       >= 5 * 6^(-ceil(2/sqrt r)).                          (5)

This is a genuine lower on the common positive cross spectral weight of the actual two physical endpoints. It improves the old exp(-const/r) lower to exp(-const/sqrt r), at the same order of positive spectral threshold. Since the true compact S has finite rank above r/16, one actual positive eigenprojection there has common coefficient at least the RHS divided by that true rank; its finite rank can be bounded using the new full Schatten estimate rather than an uncontrolled spin cutoff. A bound on the signed aggregate projection onto the entire window does not follow, since different positive eigenvalues may have negative or positive cross coefficients. Likewise modes from (5) need not be principal or near one.

## 4. Relation to the actual physical source and full pressure question

For the specified real curved mirror geometric preparations of the previous sharply evaluated amplitude at magnitude J^-141, substitute the newer complete whole-pressure upper J^-7+epsilon to get the prior stated direct relative floor r=order J^-134-epsilon/polylog for sufficiently large J. Then (2) is a genuine polynomial lower on each actual positive spectral projection at lambda>=r/2, with exponent about 402 in J rather than an exponentially small cross projection bound. The common cross lower (5) still decays very fast, but is quantitatively stronger than the previous binomial coefficient route. The actual adjacent self-response (3) is positive at all specified successive depth pairs. The original true upper on the full outgoing norm of the fixed source remains J^-80/3+epsilon, so significant original normalized response or fixed positive principal occupation of that exact regular source imposes the earlier conditional restriction on rho. None of these positive-spectrum advances alone fixes the gap J^-48 <= rho <= J^-7+epsilon, establishes common order-one principal geometry weight, or a continuum proper-time limit.

PositiveGeometrySpectrum.lean formalizes the scalar cubic-mass, positive-window, recurrence-sign and cross-weight comparison nuclei. The Jensen moment inequalities for the genuine full spectral measure, exact CP odd positivity, actual Chebyshev polynomial coefficients and ordinary full spectral calculus are analytically proved above. No new geometry variants, paper corrections, noncompact numerical integration or projection-based alternate transfer is used.
