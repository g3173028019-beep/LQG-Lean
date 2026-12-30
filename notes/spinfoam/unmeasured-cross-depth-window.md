[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Explicit unmeasured long-depth cross-response windows and positive spectral weight, with no unknown spectral gap

The original macro-geometric mirror CP transfer now has a fixed nominal h, complete nonzero direct geometry propagation at sharp scale and actual positive further spectral bridges. The existing fixed-endpoint common positive spectral eigenvalue/exterior-square argument shows eventual odd-depth responses for fixed J, but does not quantify their onset and cannot resolve a simultaneous growth of J and depth. Here we obtain an unconditional explicit bound on SOME ordinary unmeasured odd depth in a specified finite future interval starting at ANY prescribed depth, using only the actual whole one-band coefficient. We also give an explicit positive cross spectral-weight lower at a threshold comparable to that one-band response, not merely existence of an unspecified eigenvalue. All bounds are for the same original common-normalized full S, no intermediate labels/colors/shapes projected. The rates are extremely conservative and are NOT claims of order-one continuum propagation or principal occupation.

## 1. Actual physical hypotheses and normalization

Let Phi be the actual complete rephased pointwise mirror CP EPRL transfer at the nominal reflected integer h and fixed real gamma, and rho=||Phi|| the actual true norm. S=Phi/rho is the genuine compact self-adjoint contraction on the actual direct sum of Hilbert-Schmidt blocks. Fix any genuine positive unit Hilbert-Schmidt source X and output test Y, such as the two chosen real causal curved metric mirror caps of causal-mirror-full-asymptotic.md in its range. For the latter, B=<Y,Phi X>=Theta(J^-141)>0. Choose any known lower r satisfying

    0<r<=<Y,S X><=1.

Using the actual improved matched-h full pressure bound, a deterministic sufficiently small r_J of order J^(-859/6-epsilon) times inverse fixed polylog is available in the sharp geometry scope. The earlier arbitrary-gamma fixed-bend complete nonzero lower may also supply r (with its own conservative power), so the operator statements here apply to that case as well. All these are true whole unmeasured original physical matrix coefficients, not probabilities conditioned on a history test.

The genuine complete-positive map on the actual full blocks gives

    s_n = <Y,S^n X> >=0     for every integer n>=0.

The actual compact self-adjoint spectral resolution yields a real signed cross measure nu on [-1,1], with total variation <=1, by Cauchy on the true orthogonal spectral projections. Explicitly its coefficients are <Y,E_lambda X>, grouped by eigenvalue (including zero), not assumed each positive. Its actual moments are s_n. No sign-definite Hilbert spectrum, spectral gap, principal support, or relation to a local interpolating length is presumed.

The individual actual self-return even depths already obey simple unconditional bounds: for X (and similarly Y), ||S X||_2>=r from the cross matrix element, and the true positive self spectral measure and scalar Jensen give

    <X,S^(2k) X> >= ( <X,S² X> )^k >= r^(2k)

for every k>=1. This involves no artificial intermediate macro sector. The cross response can be more delicate because of its signed spectral coefficients and possible finite-depth cancellations.

## 2. A true odd-depth interval lower with explicit depth and r dependence

For any given integer k>=1, let alpha=r/4 and choose

    L = ceil[ (2/r) log(16 k/r) ] .

This is a finite positive integer. Consider the real Chebyshev polynomial T_L of the first kind and set

    c=(1+alpha²)/(1-alpha²),   d=2/(1-alpha²),
    p(t) = 1 - T_L(c-d t)/T_L(c).

Since c>1 and T_L(c)>=1, this is an ordinary real polynomial degree at most L, with EXACTLY vanishing constant term p(0)=0. Its important properties are elementary:

* For 0<=t<=alpha², c-dt is in [1,c]. The Chebyshev T_L is positive increasing there, so 0<=p(t)<=1.
* For alpha²<=t<=1, c-dt is in [-1,1]. Hence |1-p(t)|<=eps=1/T_L(c).
* Since arcosh(c)=2 artanh(alpha)>=2alpha,
      T_L(c)=cosh(L arcosh(c)) >= (1/2) exp(2 L alpha),
  our choice of L gives eps<=r/(8k).

Define the real odd polynomial

    P_k(lambda)=lambda [p(lambda²)]^k.

If |lambda|<=alpha, both 0<=[p(lambda²)]^k<=1, so |P_k(lambda)-lambda|<=alpha=r/4. Otherwise use |p-1|<=eps and the scalar inequality |p^k-1|<=k eps(1+eps)^(k-1)<= (r/8) exp(r/8)<r/4. Thus uniformly for lambda in [-1,1],

    |P_k(lambda)-lambda| <= r/4.

Functional calculus for the ACTUAL full contraction therefore proves

    <Y,P_k(S)X> >= s_1-r/4 >= r/2.

This is an arithmetic comparison of a polynomial in the real full physical S, NOT a modified one-step dynamics or an observable inserted into physical histories. Its monomials are ONLY true ordinary odd-depth powers, ranging from 2k+1 to 2kL+1, since p has zero constant term.

To turn this nonzero comparison into an explicit depth-window floor, bound the polynomial coefficient sum. Write ||.||_1 for the sum of the absolute values of coefficients. Since alpha<=1/4, c+d<=49/15, and the ordinary Chebyshev recurrence gives

    ||T_(l+1)(c-dt)||_1
           <= 2(c+d) ||T_l(c-dt)||_1 + ||T_(l-1)(c-dt)||_1.

Starting with T_0=1 and T_1=c-dt, induction proves ||T_l(c-dt)||_1<=8^l (indeed 2(c+d)+1/8<8). Divide by T_L(c)>=1 to obtain ||p||_1<=1+8^L<=2*8^L. Thus the actual polynomial P_k has coefficient ℓ1 norm <=(2*8^L)^k. All its moments are actual real nonnegative s_n. Bounding its linear combination by the largest one occurring and the absolute coefficient sum yields

    max_(k<=j<=kL) <Y,S^(2j+1)X>
                  >= r/[2 (2*8^L)^k] >0 .                   (1)

This is a guaranteed actual odd-refinement response in a finite interval after ANY chosen depth, with exactly the same geometric source/output endpoints and ALL original unrestricted intermediate histories. It does not suppose every one of those odd depths is nonzero, or predict good fidelity. The depth interval length is O(k r^-1 log(k/r)), not an unknown gap-dependent onset, and the lower magnitude is of order exp[-C k r^-1 log(k/r)] times r. For the fixed-h geometric family r_J may be an extremely small inverse power of J, so this is a conservative but uniform two-parameter guarantee even when k=k(J) grows arbitrarily. It can be much worse than the eventual actual fixed-J positive cross spectral rate when the spectral separation is known, but does not require that separation.

No new time-averaged transfer was substituted for S. Equation (1) is precisely an existence lower on one of its independently ordinary physical odd powers in the stated finite interval.

## 3. Actual positive cross spectral weight (not only a nonzero common eigenvalue)

There is also a quantitative although weak positive-spectrum cross weight bound at a known relative threshold. Put q=r/8 and n=ceil(8/r). Use another elementary polynomial comparison, with all NONNEGATIVE coefficients:

    <Y,(I+S)^n X>
        = sum_(j=0)^n binomial(n,j) s_j >= n r >=8.

Split its true signed cross measure at q>0. On every lambda<q in [-1,1] the multiplier (1+lambda)^n is nonnegative and <=(1+q)^n <= exp(n q) <= exp(9/8)<4. Because nu has total variation <=1, the absolute contribution from that entire part, including ALL negative spectrum, is <4. Consequently

    integral_(lambda>=q) (1+lambda)^n dnu(lambda) >=4.

All terms with a negative cross coefficient can only decrease that value. The positive variation of the cross measure in this actual positive spectral window therefore satisfies

    sum_(lambda>=r/8, c_lambda>0) c_lambda >= 4 * 2^(-n).    (2)

This is a true quantitative amount of positive grouped cross-projection weight, not just the previous qualitative existence of a common positive eigenvalue or a first-moment bound on either endpoint's self spectral measure. It need not equal the signed aggregate projection onto the entire window; cancellations between different positive eigenvalues remain possible. Since the true compact S has finitely many eigenvalues (counted with multiplicity) above q, at least one of its actual E_lambda has cross coefficient

    <Y,E_lambda X> >= 4*2^(-ceil(8/r)) / M_+(r/8)>0,
    lambda>=r/8,

where M_+(q) is the ACTUAL positive spectral count on that threshold. Neither the largest visible common eigenvalue nor the full principal is being identified here.

If an explicit conservative count is useful, the established genuine full spectral-tail bound of full-spin-hyperbolic-budget-spectral-cutoff gives, for every fixed p>36,

    ||T_h||_(S_p)^p <= C_p J^((20/3)p) (1+log J)^B_p ,

by summing the pth powers of its actual singular-value estimate. Therefore

    M_+(r/8) <= C_p J^((20/3)p) polylog(J) / (rho r/8)^p.

For the sharp actual curved geometry one may choose r=B/(2 rho) (its actual value, bounded below by the deterministic r_J above); then rho r=B/2 is comparable to J^-141, giving an explicit finite polynomial count budget. Combined with (2) this supplies one positive full spectral component with a known conservative exponentially small-in-1/r cross coefficient. The lower is generally far from order one, and leaves open principal occupation even in the explicit geometric sectors.

The same exact calculations apply if X,Y are normalized positive mixture states on an actual geometric code or outgoing fan with a certified one-band cross moment. They require neither a fictitious positivity of every Lorentzian history nor a repeated readout of intermediate geometry. The actual full compact transfer, its norm and its genuine full signed spectral measure are the only operators compared here.

Verification: UnmeasuredCrossDepthWindow.lean checks the elementary finite support/depth inequalities and scalar margin algebra. The Chebyshev recurrence, uniform polynomial approximation, true full spectral functional calculus and elementary positive moment split give the stated analytic bounds. The one-band physical r and optional count use the actual previous Lorentzian estimates, not a substitute kernel or unproved principal normalization. No full build or new noncompact numerical test.
