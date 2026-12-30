[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact nonintegrability of the minimal horizon thermodynamic first law at fixed polymer scale

## Scope
Work on the actual symmetric rotating effective LQG compact object of Brahma–Chen–Yeom, [arXiv:2012.08785v3](https://arxiv.org/abs/2012.08785v3), Eqs.2–6, 24–30. The metric comes from the revised Newman–Janis prescription, not from a known covariant quantum gravitational action. We do not assume it obeys an Einstein vacuum first law; instead we compute a physical compatibility test for the ADM charges, actual Killing-horizon temperature and angular potential **within the specified metric family**. The result is stronger than failure of the area entropy alone: with the original polymer scale λ_k held fixed, **no smooth entropy state function of M,J on the symmetric two-parameter nonextremal black-hole family can satisfy the minimal law dM=T dS+Ω_H dJ**. This does not rule out a different physical family, additional independent hair/work, a modified identification of charges, or a complete underlying covariant thermodynamic construction. It is not a refutation of the source's stated metric and shadow results.

## 1. Restore dimensions and physical parameter dependence

Let M=M_B=M_W>0 be the two equal asymptotic masses of the chosen symmetric family, and a=J/M with 0<a<M (choose positive spin). The source's dimensionless quantum parameter is
\[
 A_\lambda=\tfrac12(\lambda_k/M^2)^{2/3}.
\]
It is crucial to hold the actual original polymer scale λ_k>0 fixed, not the dimensionless A_\lambda, when varying mass. Define length-squared parameters
\[
 q=6A_\lambda M²=3\lambda_k^{2/3}M^{2/3},\qquad
 c=8A_\lambda M²=\tfrac43 q,\quad
 q_M=\tfrac{2q}{3M},\ c_M=\tfrac{2c}{3M}.
\]
Here c is a parameter, not a speed of light; set G=1 throughout the thermodynamic equations and use Hawking T=κ_H/(2π). Reinsert physical G in charges/entropy if desired; constant normalization does not affect closure. Let h(y)=√(y²+c), b²=h(y)²−q, P(y)=b²+a², Δ=h(y)²−2Mh(y)+a². Simplification follows directly from original Eqs.2–5 (and independently from arXiv:2310.00253 Eqs.9–15). Hereafter h without argument denotes the outer horizon value
\[
 h=M+\sqrt{M²-a²},\qquad M<h<2M,\quad h²+a²=2Mh,\qquad
 y_H=\sqrt{h²-c}>0 .
\]
We restrict to strict nondegenerate horizons on the positive asymptotic end, y_H>0. This includes either of the source's black-hole transition-surface subbranches when the outer horizon is strict. The independent coordinates (M,h) are valid on this open domain because a=√(2Mh−h²)>0 and ∂J/∂h=M(M−h)/a≠0. The horizon area radius combination is P_H=h²−q+a²=2Mh−q>0: since c<h² and q=3c/4, b_H²=h²−q>h²/4>0.

## 2. Actual charges, temperature and angular potential

The source's asymptotic metric and ADM mass Eq.30 give M; the asymptotic cross coefficient is g_{tφ}=−2Ma sin²θ/r+O(r^-2), yielding ADM angular momentum J=Ma in the stationary asymptotically flat end. This can also be read from the asymptotic shift's standard angular momentum surface integral. We are not using its interior function M(y) as the ADM mass.

On the outer horizon the null generator is χ=T+Ω_H Φ where
\[
 \Omega_H=a/P_H,\qquad \mathcal A_H=4πP_H .
\]
The angular velocity follows from the actual tφ metric block at Δ=0; the area follows from gθθ=ρ² and gφφ=P_H² sin²θ/ρ² there with the actual regular azimuthal period. The true surface gravity measured with unit asymptotic T normalization is
\[
 \kappa_H=\Delta_y'(y_H)/(2P_H)=\frac{(h-M)y_H}{h P_H},\qquad
 T_H=\frac{(h-M)y_H}{2π h P_H}.
\]
For an independent local derivation, the Killing generator norm near a nondegenerate horizon is χ²=−ρ_H²Δ/P_H²+O((y−y_H)²), since the shift's difference from Ω_H vanishes linearly and enters quadratically. At fixed θ the exterior proper normal distance on a t slice is
\ell=2\sqrt{\rho_H²(y−y_H)/\Delta_y'(y_H)}+o(\sqrt{y−y_H}).
The ratio √(−χ²)/\ell tends to Δ_y'/(2P_H), independent of θ; it is the Rindler surface gravity with the stated generator. Since dh/dy=y/h, the extra y_H/h factor relative to a naive Kerr h-coordinate derivative is essential. In particular all quantities here are exact invariants of the given rotating metric family.

## 3. Exact differential and its nonzero curl

The minimal first law at fixed λ_k would require the one-form
\[
 \alpha=\frac{dM-\Omega_H\,dJ}{T_H}
\]
to be exact, irrespective of whether the entropy is area/4. Differentiate h²+a²=2Mh, obtaining a da=h dM+(M−h)dh. Hence a dJ=a²dM+Ma da and
\[
 P_H dM-a\,dJ =
 [h(h-M)-q]dM+M(h-M)dh .
\]
With F=h/y_H=(1−c/h²)^{-1/2}>1, we obtain the exact form
\[
 \alpha/(2π)=F\left[\left(h-\frac{q}{h-M}\right)dM+Mdh\right].
\]
The area entropy S_A=πP_H has coefficient 2πM along dh at fixed M, already different from the true \alpha_h=2πMF, for every q>0. But one may ask whether some other entropy could work.

Set A_M=F(h−q/(h−M)) and A_h=FM. The difference of cross derivatives at fixed λ_k is D=∂_h A_M−∂_M A_h, using ∂_h F=−cF³/h³ and ∂_M F=c_M F³/(2h²). It is
\[
 D=\frac{Fq}{(h-M)^2}-F³\left[\frac c{h²}-\frac{cq}{h³(h-M)}+
                       \frac{M c_M}{2h²}\right].
\]
Put x=(h−M)/h∈(0,1/2), u=c/h²∈(0,1), and use c/q=4/3, M c_M/(2q)=4/9. Then
\[
 \frac{h² D}{F³ q}=\frac{1-u}{x²}+\frac{u}{x}-\frac{16}{9}.
\]
The convex combination of x^{-2} and x^{-1} is ≥x^{-1}>2, whereas 16/9<2. Thus D>0 throughout the strict, physically varied original symmetric black-hole domain. Equivalently, multiply by x²: the numerator is (1−u)(1−x)+x(1−16x/9)>0, a particularly simple exact positivity certificate. The exterior derivative of α is therefore nonzero everywhere on this open two-dimensional family, with orientation determined by the order of M,h. No smooth local entropy S(M,J;λ_k) can have dS=α on any open neighborhood, even if arbitrary corrections to the horizon-area formula are admitted.

A cross-check without differentiating both coefficients is possible: the spin-direction component integrates at fixed M to S_*(M,h)=2πM\sqrt{h²-c}+f(M), because ∂_h\sqrt{h²-c}=h/y_H. The remaining mismatch in its M derivative must be supplied by f'(M), but the exact difference after dividing by 2π is
\[
 \frac{q}{y_H}\left(\frac{16}{9}-\frac{h}{h-M}\right)-\frac{f'(M)}{2π}.
\]
The h-dependent first term is strictly negative and varies strictly with h by the positive curl above; no function of M alone can supply it. At q→0, y_H→h, the original Kerr exact differential reappears, α→2π(hdM+Mdh)=d(2πMh)=d(\mathcal A_K/4). The obstruction is not a normalization error of that Kerr limit.

## 4. Physical interpretation and limited conclusion

The mismatch uses the actual fixed original polymer scale and ADM charges of the given rotating geometry. Simply adding a conjugate Ξ dλ_k to the minimal law cannot repair its nonclosure after restriction to λ_k=constant. A consistent completed thermodynamics could include another independent effective matter or white-hole hair work whose pullback to M_B=M_W=M contributes nonzero work even when λ_k is fixed; it might require a different physical phase-space family from this NJA metric, or extra charges or altered dynamics. This is a precise obstruction only to the three specified thermodynamic observables being related by a single entropy potential and no such additional work. It is inappropriate to claim this is a contradiction of diffeomorphism-invariant quantum LQG, since the source explicitly does not derive the rotating metric from that covariant dynamics. The finite work-free first-law obstruction is instead useful for deciding what is required of a future rotating-LQG physical variational completion.

## Verification boundary

RotatingLQGFixedPolymerFirstLaw.lean checks exact rational identities for the first-law numerator, spin integration residual, and strict dimensionless curl inequality. The derivation of metric horizon invariants, differentiation, state-space integrability and physical interpretation is analytic as above, not claimed to have been kernel-proved. No full build and no literature-error allegation.