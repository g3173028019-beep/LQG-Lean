[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp extremal curvature-coupled scalar threshold on the actual KSW vacuum exterior

## Scope and result

Take the actual static improved KSW effective vacuum exterior of Kelly–Santacruz–Wilson-Ewing, [arXiv:2006.09302](https://arxiv.org/abs/2006.09302), Eqs.4.16–18. It has exact negative spacetime Ricci scalar, although it is the effective analogue of vacuum. A spectator massless scalar with a specified conventional nonminimal curvature coupling obeys (\Box−ξ\mathcal R)\Phi=0 on this physical metric. This is a genuine new test-field prescription, not the different canonical nonminimal coupling used in the prior EMG results, and not a claim that all LQG matter must use this ξ. We give an exact sufficient scalar linear mode-stability bound for every strict nonextremal exterior, including the conformally coupled ξ=1/6 scalar, and prove the sharp limit of the onset of negative modes as extremality is approached, with arbitrarily many unstable modes near extremality above threshold. The threshold equals the actual near-horizon AdS_2 BF value, but the global proof shows there is no earlier instability at a smaller coupling due to the full exterior. No claim of nonlinear scalarization or validity of the effective exterior near a Planck-scale extremal object; this is the exact mathematical physical-wave question on the given metric.

## 1. Actual curvature, physical radial wave form and extremal parameters

Use r physical areal radius, M=GM_adm geometrized positive mass, x=r/M, α=4γ²Δ/M², κ=8πG if needed. The actual PG vacuum metric with lapse one is equivalent in its strict static outer exterior to
\[
 ds²=-F(r)dT²+F(r)^{-1}dr²+r²dΩ²,\quad F(x)=1-\frac2x+\frac{\alpha}{x^4}.
\]
The source's Eq.4.18 gives exactly \(M²\mathcal R=-6\alpha/x^6\). This is the physical scalar curvature of the given metric (also follows directly from −F''−4F'/x−2(F−1)/x²). The strict outer horizon x_H∈(3/2,2) satisfies
\[
 \alpha=x_H^3(2-x_H),\qquad 0<\alpha<\alpha_e=27/16.
\]
At α=α_e the root is double at x_e=3/2, so we distinguish this limiting geometry from each strict nonextremal exterior.

The actual Lagrangian for a *test* scalar massless field with curvature interaction is proportional to \(-\frac12[(\nabla\Phi)^2+\xi\mathcal R\,\Phi^2]\). On spherical harmonics \ell and time dependence e^{-i\omega T}, use u=x R_\ell(x) and dimensionless tortoise s, ds/dx=F^{-1}. The exact radial operator is
\[
 H_{\xi,\ell}=-\frac{d²}{ds²}
  +F\left[\frac{\ell(\ell+1)}{x²}+\frac{F_x}{x}
                              -\frac{6\xi\alpha}{x^6}\right].
\]
Its real smooth potential tends to zero at both ends for each strict nonextremal α and is bounded, integrable. The usual self-adjoint real-line Schrödinger operator has essential spectrum [0,∞) by a compact decaying bounded-potential perturbation, and negative eigenvalues are discrete. A negative eigenvalue −\eta² produces an actual growing mode e^{\eta T/M} with regular future-ingoing horizon exponent u∼e^{\eta s} and decaying infinity. Conversely absence of negative spectrum excludes every such growing radial bound mode; for this static real operator any upper-half-plane decaying-end frequency must have real ω², negative if Imω>0, by self-adjointness. This is the actual physical equation and boundary conditions, not a WKB potential estimate.

On compact test functions transform back to R=u/x and integrate by parts. The exact quadratic form, up to the same fixed positive normalization, is
\[
 Q_{\xi,\ell}[R]=\int_{x_H}^\infty \left[p(x)|R'|²+
                   \ell(\ell+1)|R|²-\frac{6\xi\alpha}{x^4}|R|²\right]dx,
 \quad p=x²F=x²-2x+\alpha/x² .
\]
The cancellation of the F'/x term is precisely the standard physical radial rescaling; thus this form preserves negative directions. It is enough to estimate compactly supported tests since they are a form core of the real-line Schrödinger problem via u=xR and tortoise coordinates.

## 2. Exact global Hardy certificate for the BF coupling and stronger strict bound

Choose the positive comparison function f(x)=(x−3/2)^−1/2 on x>x_H≥3/2 and set t=x−3/2. The ground-state transform for compact R gives
\[
 \int p|R'|²=\int p f²|(R/f)'|²+
                 \int V_f |R|²,\qquad
 V_f=-\frac{(pf')'}{f}=\frac{p'}{2t}-\frac{3p}{4t²}.
\]
This is an exact integration-by-parts identity with no endpoint terms on compact tests, independent of whether f solves an actual radial equation. The following polynomial identity is the useful global certificate:
\[
 4t²x^4\left(V_f-\frac{3\alpha}{2x^4}\right)
 =G_\alpha(x)
 =x^6-4x^5+6x^4-\frac{\alpha}{2}(26x²-48x+27).
\]
At the true extremal value it factorizes exactly as
\[
 G_{\alpha_e}(x)=\frac{(2x-3)^3(4x³+2x²+6x+27)}{32}\ge0
 \qquad(x≥3/2).
\]
For all strict smaller α,
\[
 G_\alpha=G_{\alpha_e}+\tfrac12(\alpha_e-\alpha)
             (26x²-48x+27),\qquad
 26x²-48x+27=26t²+30t+27/2.
\]
Thus \(G_\alpha≥13(\alpha_e-\alpha)t²\), proving the uniform actual exterior inequality
\[
 V_f\ge \left[\frac32\alpha+\frac{13}{4}(\alpha_e-\alpha)\right]x^{-4}.
\]
This is a global Hardy bound, not only an AdS_2 local approximation. Also α/x⁴≤α/x_H^4=(2−x_H)/x_H<1/3 for nonextremal branch. Hence for every integer \ell≥0,
\[
 \ell(\ell+1)\ge3\ell(\ell+1)\alpha/x^4.
\]
Combining, the full physical radial form is nonnegative for all
\[
 \xi\le \frac14+\frac{\ell(\ell+1)}2
            +\frac{13(\alpha_e-\alpha)}{24\alpha}.
\]
This proves no unstable upper-plane normal modes in that strict coupling range for each nonextremal α. In particular all angular sectors of the conformally coupled massless spectator (ξ=1/6) are stable in this mode sense throughout the specified family. It does not assert decay rates or nonlinear stability. Negative ξ are automatically covered. The extra positive gap in the sufficient threshold shrinks to zero at extremality.

For any fixed strict α, sufficiently positive ξ actually causes negative form directions: any nonzero compactly supported smooth R has finite positive kinetic/angular integrals and strictly positive α∫|R|²/x⁴. Increasing ξ decreases its form value without bound. Therefore define finite critical \xi_c(\alpha,\ell)=\inf\{\xi\ge0:N_-(H_{\xi,\ell})≥1\}. Monotonicity in ξ is clear from the negative curvature sign. The explicit Hardy bound proves
\[
 \xi_c(\alpha,\ell)\ge \frac14+\ell(\ell+1)/2+
                        \frac{13(\alpha_e-\alpha)}{24\alpha}.
\]
This lower bound suffices to rule out a global pre-BF instability even for large curvature corrections, irrespective of WKB validity. For an illustrative finite upper bound on the dipole-index-zero scalar sector, trial R=x^{-2} yields
Q_{\xi,0}=4/(3x_H^3)-2/x_H^4+(4-6\xi)\alpha/(7x_H^7). The trial can be approximated by compact support with arbitrarily small form error: horizon logarithmic cutoff since p∼(x-x_H) and ordinary tail cutoff since R decays as x^-2. Its negative value for sufficiently large ξ produces a genuine negative mode. The exact critical value for each finite α is not asserted from this simple trial.

## 3. Near-extremal actual throat and strict sharpness

At extremality set t=x-3/2. Exact Taylor expansion of the same metric gives
\[
 p(x)=2t²+O(t³),\qquad \alpha_e/x^4=1/3+O(t).
\]
The 2D static throat F=(8/9)t²+O(t³) has AdS_2 radius squared in physical units L_2²=9M²/8=r_e²/2, and \mathcal R(r_e)L_2²=−1. The effective angular+curvature mass in that throat is \(m_\mathrm{eff}² L_2²=\ell(\ell+1)/2-\xi\), so the local BF threshold is \xi_{BF}=1/4+\ell(\ell+1)/2. We now prove genuine mode instability of actual sufficiently near-extremal *exteriors* above that threshold, instead of inferring it solely from the local throat geometry.

At the exactly extremal limit choose a smooth compactly supported test R(t)=t^{-1/2}g(\log t), supported strictly at positive t in an arbitrarily deep finite logarithmic interval. In τ=log t,
\[
 \begin{split}
 \int 2t²|R'|² dt&=2\int |g'-g/2|²dτ
                 =2\int|g'|²dτ+\tfrac12\int|g|²dτ,\\
 \int [\ell(\ell+1)-6\xi\alpha_e/x^4]|R|²dt
     &= [\ell(\ell+1)-2\xi]\int|g|²dτ+
                                  O(\sup t)\int|g|²dτ .
 \end{split}
\]
The error in the exact kinetic form from p−2t² is likewise O(sup t) times a fixed constant times \int(|g'|²+|g|²)dτ, since p/t²=2+O(t). Thus
\[
 Q_{\xi,\ell}^{e}[R]
   =2\int|g'|²dτ+
       [\tfrac12+\ell(\ell+1)-2\xi]\int|g|²dτ+o(1)
\]
under translation of the fixed g arbitrarily far into the throat. If ξ>\xi_{BF}, the mass coefficient is strictly negative. Choose a smooth compact g with long enough support so its derivative norm is arbitrarily small relative to its norm (take a fixed profile stretched in τ). Translating it far into the throat preserves those norms and makes the geometric error small, yielding a strictly negative form direction. Moreover choose any prescribed number n of disjoint such translated logarithmic supports sufficiently deep in the throat; each has strictly negative quadratic form and their span is negative definite by disjoint support. All these are supported at positive fixed t, away from the exact horizon, though perhaps very small.

As α increases to α_e through strict nonextremal values, x_H decreases to 3/2. For each *fixed finite collection* of these compact positive-distance test supports, the actual strict nonextremal horizon eventually lies below all of them and the true forms Q_{\xi,\ell} converge smoothly there to the extremal form. The negative span therefore persists in the actual strict black-hole exterior for sufficiently near-extremal α. By min-max this gives at least n genuine negative eigenvalues, hence n growing regular bound modes of the actual physical scalar field. This argument establishes divergence of the negative mode count in liminf as α→α_e for any fixed ξ>\xi_{BF}, not an unsupported assumption about an infinite throat boundary condition at nonzero temperature.

Combining with the exact global Hardy bound from §2 yields the sharp onset limit
\[
 \lim_{\alpha\uparrow\alpha_e}\xi_c(\alpha,\ell)
            =\frac14+\frac{\ell(\ell+1)}2 .
\]
In particular ξ=1/6 remains below the physical curvature-induced mode-instability threshold of this family even in this limiting sense, whereas any fixed ξ>1/4 in the \ell=0 sector leads to arbitrarily many unstable modes sufficiently near the degenerate horizon. This is a controlled global scalar-wave threshold result for the original geometry, not a claim that the homogeneous quantum dynamics or all matter couplings are unstable. Its validity as a phenomenological prediction for actual Planck-scale black holes requires the usual effective-theory qualification.

## Verification boundary

KSWNonminimalScalarThreshold.lean supplies independent exact rational polynomial factorization and shift algebra for the full exterior Hardy certificate, horizon weight comparison, extremal BF sign, and explicit test threshold numerator. The actual geometric Ricci, self-adjoint physical radial operator, ground-state form identity, compact test construction, min-max and limiting onset are analytic arguments here, not claimed already kernel-checked by the finite algebra. No full-build, no literature-error allegation, no nonlinear endpoint.