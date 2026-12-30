[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual extremal KSW scalar growth tower and convergence from strict horizons

The two previous KSW nonminimal scalar packets gave the exact onset limit and growth of the number of near-extremal unstable radial modes for \xi>\xi_{BF}=1/4+\ell(\ell+1)/2. We now quantify the actual limiting extremal **frequency scale**, not only its mode count. At precisely the extremal exterior, the physical radial Schrödinger operator has an infinite tower of negative spectral values accumulating at zero with an exact logarithmic exponential rate fixed by the AdS_2 deficit. Each fixed tower eigenvalue is the limit of actual growing modes of the strict nonextremal original effective exterior. This treats the selected matched physical test curvature coupling (\Box−ξ\mathcal R)\Phi=0 on the original KSW vacuum metric Eq.4.16–18, arXiv:2006.09302; it does not claim a complete full QG near-remnant description, nor nonlinear scalarization. In particular the strict-horizon mode interpretation is established by convergence and the previously proved regular boundary condition. We do not require an additional choice of quantum extension across the exactly degenerate internal horizon.

## 1. Actual extremal potential has an inverse-square tail with exact coefficient

Use dimensionless x=r/M, α=4γ²Δ/M², original F_α=1−2/x+α/x⁴, curvature M²\mathcal R=−6α/x⁶. At α_e=27/16 the outer root is double at x_e=3/2. Let t=x−x_e>0 and define dimensionless true optical/tortoise coordinate ds/dx=1/F, normalized by s=0 at an arbitrary fixed outer x0>x_e. Then
\[
 F_e(t)=(8/9)t²+O(t³),\quad
 s=-\frac{9}{8t}+O(\log t),\quad
 t=\frac{9}{8|s|}+O\left(\frac{\log|s|}{s²}\right)
 \quad(s\to-\infty).
\]
These coefficients follow from F_e''(x_e)=16/9, the exact geometry. The actual separated physical massless-scalar radial equation uses
\[
 H_{\alpha,\xi,\ell}=-\frac{d²}{ds²}+V_\alpha(s),\qquad
 V_\alpha=F_\alpha\left[\frac{\ell(\ell+1)}{x²}
                           +F_{\alpha,x}/x-\frac{6\xi\alpha}{x^6}\right].
\]
This operator is the one on u=x R in the genuine tortoise coordinate, with time dependence e^{-iωT/M}; negative eigenvalue −η² gives rate η/M in asymptotically normalized time when the physical horizon boundary is ingoing. At extremality the bracket tends
\[
 B_e=\frac49 \ell(\ell+1)-\frac89 \xi .
\]
Combining the true tortoise expansion yields
\[
 V_e(s)=-\frac{C}{s²}+
          O\!\left(\frac{\log|s|}{|s|^3}\right),\qquad
 C=\xi-\frac{\ell(\ell+1)}2,\qquad
 C-\tfrac14=\xi-\xi_{BF}>0 .
\]
This exact coefficient is the actual near-horizon AdS_2 BF deficit expressed in the fixed exterior time coordinate. The subleading terms are controlled; treating the potential as exactly inverse-square at all radii is neither required nor correct. At the asymptotically-flat positive end V_e(s)=\ell(\ell+1)/x²+O(x^{-3}), with the l=0 positive leading 2/x³; below only bounds on the negative far tail are needed. The real-line potential is smooth bounded and decays both ends, so H_e is self-adjoint on H²(ℝ), essential spectrum [0,∞). Below zero all eigenvalues are discrete, simple, and accumulate only at zero if infinite.

## 2. Exact negative spectral count below a small energy

Fix supercritical D=C−1/4>0. Let q=−s be the positive coordinate on the horizon tail, initially q≥Q with Q large fixed. For any ε>0 sufficiently small, increase Q so
\[
 -(C+\epsilon)/q²\le V_e(-q)\le -(C-\epsilon)/q²,\qquad
 C-\epsilon>1/4 .
\]
For E>0 let N_e(E)=#\{eigenvalues of H_e<−E\}, finite for each E. Impose ordinary Dirichlet cuts at the two finite matching ends of a compact middle interval. These are purely min-max comparisons; the negative index of H_e+E differs from the sum of cut regional indices by at most two. The middle interval has uniformly bounded negative index as E↓0 since its bounded smooth potential has compact resolvent. Choose the far positive end sufficiently large that its negative part is controlled by the subcritical Hardy bound: for fixed \ell≥1 its potential is eventually nonnegative, and for \ell=0 its positive 2/x³ leading term also makes it nonnegative; even a generic O(x^-3) negative remainder would be bounded by a sufficiently small inverse-square coefficient and Hardy. Thus this end adds at most a fixed count. The divergent count is from the extremal horizon tail.

For the comparison tail operator −d²/dq²−B/q²+E with B>1/4 and Dirichlet at Q, put u(q)=\sqrt q\,g(\tau), τ=log q. Its exact compact-core quadratic form is
\[
 \int_{\log Q}^\infty [|g'|²-(B-\tfrac14)|g|²+
                           E e^{2\tau}|g|²]d\tau .
\]
This is an invertible core transformation preserving sign count rather than a unitary identification of both L² norms; min-max via compactly supported form cores suffices. The cross term in |g'+g/2|² integrates to zero. Let d=B−1/4>0. At \tau_+(E)=\frac12\log(d/E) the zeroth-order coefficient becomes nonnegative; for larger τ this tail has no negative directions. Split at τ_+ by one Dirichlet condition. On the lower finite interval, the form is bounded below by ∫(|g'|²−d|g|²). Its negative index gives the upper bound
\[
 N_B(E)\le \frac{\sqrt d}{2π}\log(1/E)+O_{B,Q}(1)
\]
using the ordinary Dirichlet sine eigenvalues. For a lower bound choose any η∈(0,d); on \log Q≤τ≤\tau_-(E)=\frac12\log(\eta/E), the same physical form is bounded above by ∫(|g'|²−(d-\eta)|g|²). Dirichlet test functions there give
\[
 N_B(E)\ge \frac{\sqrt{d-\eta}}{2π}\log(1/E)+O_{B,Q,\eta}(1).
\]
Send η↓0. Therefore the comparison Coulomb-like inverse-square tail has exact log negative count coefficient \sqrt{B−1/4}/(2π), without an extra factor from a doubled throat or wrong radial coordinate. The true tail comparison with B=C±ε and the finite rest indices then gives
\[
 \lim_{E\downarrow0}\frac{N_e(E)}{\log(1/E)}
      =\frac{\sqrt{\xi-\xi_{BF}}}{2\pi}.
\]
This is a spectral count in growth-rate-squared threshold E at fixed *exact extremal* geometry, distinct from the earlier near-extremal count with E=0 and varying α.

In particular there is an infinite sequence of actual negative radial eigenvalues −\eta_j², ordered from most negative upward, with η_j>0 decreasing to zero. Simplicity and the count formula give
\[
 \lim_{j\to\infty}\frac{\log(1/\eta_j)}j
       =\frac{\pi}{\sqrt{\xi-\xi_{BF}}}.
\]
Thus the physical growth frequency scale of the extremal exterior has an exponentially accumulating tower. This establishes the logarithmic exponent only, not an exact constant prefactor or consecutive eigenvalue ratio from the count alone. The fixed mass rescaling η_j/M does not change that exponent.

## 3. Each fixed limiting mode persists in the strict actual black-hole exterior

There is no artificial boundary idealization in passing to α_e. For each strict α<α_e use s_α(x)=∫_{x0}^xdu/F_α(u) with the same large fixed x0. This maps (x_H(α),∞) bijectively to ℝ, and the true V_α(s) is a bounded real multiplication potential on the shared physical-normalized coordinate line. On every compact s interval, the inverse x_α(s) converges (including derivatives) to x_e(s) by smooth dependence of the original coordinate ODE dx/ds=F_α(x), since the fixed extremal solution stays at positive distance above x_e on compact intervals. Consequently V_α→V_e uniformly on compact s.

The convergence is actually uniform on the whole line. At s≤−S, x ranges in [x_H(α),x_α(−S)] by monotonicity; for α near α_e this entire interval lies arbitrarily close to x_e once S large (because x_α(−S)→x_e(−S)→x_e as S→∞). The physical F factor vanishes at the moving horizon and F and the bracket in V depend continuously on x and α there with a uniform bounded bracket. Thus the potential is uniformly small in this true near-horizon tail for all sufficiently near-extremal α. At s≥S one similarly has x≥x_α(S) large uniformly and the asymptotically decaying potential uniformly small. These two tail estimates plus compact convergence prove \|V_\alpha-V_e\|_\infty→0. The real-line operators have common H² domain and differ by a multiplication operator of vanishing norm, so their nonreal resolvents converge in norm by the resolvent identity. Equivalently the bounded perturbation min-max estimate controls each isolated fixed negative eigenvalue while it stays below the continuum.

Thus each fixed strict negative extremal eigenvalue −η_j² is approached by a corresponding strict nonextremal radial eigenvalue. It remains negative for all sufficiently close strict exteriors and then represents the actual regular future-ingoing, exponentially decaying massless curvature-coupled scalar mode already established from the true nonextremal physical equation. The strict-horizon growth rate therefore tends to η_j/M. This proves the limiting frequency tower has observable near-extremal counterparts in the actual given metric, without assuming every element of an infinite sequence persists at a fixed nonzero extremality gap. At strict α there are finitely many negative modes, and the previous packet counts their number as the gap goes to zero. Exact degenerate-horizon smooth extension of all test quantum states is not needed for this conclusion; finite-energy radial bound eigenmodes of the extremal exterior and norm convergence suffice.

## Verification boundary

KSWEextremalScalarGrowthTower.lean checks finite exact extremal F''/Ricci coefficients, true inverse-square coefficient and BF deficit, and the logarithmic form/exponent arithmetic. The actual tortoise asymptotics, self-adjoint Schrödinger realization, inverse-square tail counting, finite-cut index arguments and norm-resolvent convergence are analytical proofs rather than claims of a fully Lean-verified scalar wave equation. No full-build, no paper error allegation.