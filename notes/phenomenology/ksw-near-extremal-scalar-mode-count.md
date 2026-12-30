[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact logarithmic growth of the physical supercritical scalar unstable-mode count near extremality

The preceding ksw-nonminimal-scalar-bf-threshold.md established on the actual static KSW improved vacuum metric (Kelly–Santacruz–Wilson-Ewing 2006.09302 Eq.4.16–18) a global Hardy no-instability range and sharp limiting onset \xi_{BF}=1/4+\ell(\ell+1)/2 for a massless spectator with conventional local curvature coupling (\Box−ξ\mathcal R)\Phi=0. Here we determine the exact leading count of genuine negative radial spectral values on the strict near-extremal exterior, for every fixed coupling ξ>\xi_{BF} and fixed angular degree \ell. The count diverges logarithmically with coefficient set by the actual physical BF deficit, including controlled treatment of the actual nondegenerate horizon layer and the asymptotically-flat exterior. This is an analytical spectral asymptotic, not a sequence of threshold samples or an assertion of exact growth rates of individual modes. The spectator and effective-background qualifications of that packet remain unchanged.

## 1. True horizon splitting and physical quadratic form

Recall x=r/M dimensionless areal radius, α=4γ²Δ/M², F=1−2/x+α/x⁴, p=x²F, actual Ricci scalar M²\mathcal R=−6α/x⁶. The strict outer horizon H=x_H>3/2 implies α=H³(2−H), α_e=27/16. Let δ=H−3/2>0. The exact algebra gives
\[
 \alpha_e-\alpha=\frac92\delta²+4\delta³+\delta^4 .
\]
Use throat coordinate t=x−3/2≥δ. The physical radial negative-mode form for the actual nonminimal scalar is
\[
 Q_\alpha[R]=\int_{H}^\infty
       [p_\alpha(x)|R'|²+B_\alpha(x)|R|²]dx,\qquad
 B_\alpha=\ell(\ell+1)-6\xi\alpha/x^4 .
\]
As proven in the preceding packet, the compact form core is exactly sign-equivalent by the true transformation u=xR, ds/dx=1/F, to the actual self-adjoint physical radial Schrödinger problem H_{\xi,\ell,\alpha} on the complete exterior tortoise line, not a fictitious Dirichlet boundary at the horizon. For each strict α, real smooth potential bounded and exponentially decaying at the horizon and power decaying at infinity, negative spectral eigenvalues correspond to upper-half-plane growing regular future-ingoing modes decaying at infinity. Denote their number with radial multiplicity by N_\alpha. In this proof we use the negative index of the physical compact core, which equals this spectral count by the min-max principle (each finite negative eigenbasis can be approximated in the form by compact supports and vice versa). No norm equivalence of R and u across the horizon is needed for sign indices.

The following elementary index comparison is useful: imposing a finite number of Dirichlet values at fixed intermediate radii cuts out at most that many linear conditions on the form core (or completed domain at the ordinary interior cuts). Thus the resulting direct-sum index differs from the original index by at most the number of cuts: intersect any finite negative-definite subspace with the codimension-k subspace and lose at most k dimensions. Domain restriction at these cuts is just a variational comparison, not a physical wall.

## 2. A long actual logarithmic throat with uniform constant-coefficient comparison

Fix a small positive t_0 and a large fixed number L>1, independent of δ. The intermediate region Lδ≤t≤t_0 lies outside the actual horizon for sufficiently small δ. The exact extremal Taylor expansion p_{\alpha_e}(3/2+t)=2t²+O(t³), together with p_\alpha=p_{\alpha_e}−(\alpha_e−α)/x², gives
\[
 \frac{p_\alpha}{t²}=2+O(t_0+L^{-2}),\quad
 B_\alpha=\ell(\ell+1)-2\xi+O_{\xi,\ell}(t_0+\delta²)
\]
uniformly on that entire interval. The constants are uniform for δ→0 at fixed L,t0; the L^-2 term comes from the **actual horizon split**, hence no approximation at t comparable with δ is being used.

On this interval impose Dirichlet at both ends solely for index comparison, use τ=log t, R=t^{-1/2}g(τ). The exact transformed form is
\[
 Q_\alpha=\int_{\log(L\delta)}^{\log t_0}
     \left[\frac{p_\alpha}{t²}|g'(\tau)-g(\tau)/2|²
                           +B_\alpha |g|²\right]d\tau .
\]
For any small ε>0 choose t_0 sufficiently small and L sufficiently large that on this interval, for sufficiently small δ,
\( |p_\alpha/t²-2|<ε,\ |B_\alpha-B_0|<ε \), with B_0=\ell(\ell+1)-2ξ. As |g'−g/2|² is nonnegative, form ordering directly compares to the constant-coefficient Dirichlet forms
\[
 Q_\pm=(2\pm\epsilon)\int|g'|²dτ+
         [(2\pm\epsilon)/4+B_0\pm\epsilon]\int|g|²dτ.
\]
The mixed term integrates to zero because of the Dirichlet traces. We have Q_-≤Q_α≤Q_+ on the intermediate interval. For ξ>\xi_{BF}, 1/2+B_0=−2(\xi-\xi_{BF})<0, and choose ε small so both constant potentials remain negative. On the logarithmic interval of physical length \(\mathcal L_\delta=\log(t_0/(Lδ))=\log(1/δ)+O_{L,t_0}(1)\), the negative index of A∫|g'|²−D∫|g|² (A,D>0) with Dirichlet endpoints is \(\mathcal L_\delta \sqrt{D/A}/π+O(1)\), simply the sine eigenvalues A(nπ/\mathcal L_\delta)^2−D. By min-max the intermediate physical index is between the two such counts. Taking δ→0 first and then ε→0 squeezes its coefficient to
\[
 \frac1\pi\sqrt{-\frac{1/2+B_0}{2}}
 =\frac{1}{\pi}\sqrt{\xi-\xi_{BF}}.
\]
It remains necessary to show the missing true horizon layer and far region do not add another growing logarithmic count. This is where use of the original exterior shape and horizon polynomial is essential.

## 3. True nondegenerate horizon layer contributes only bounded index

On t∈[δ,Lδ], set z=t/δ∈[1,L] and R(x)=f(z). The actual p has p(H)=0, and
\[
 p'(H)=2H-2-\frac{2\alpha}{H^3}=4\delta,\qquad
 p''(x)=2+6\alpha/x^4\ge2.
\]
Consequently \(p(H+\delta(z-1))\ge\delta²[4(z-1)+(z-1)^2]\), in particular ≥4δ²(z−1). The actual potential B_\alpha is uniformly bounded from below on this layer. After the change of variable and division by the common positive factor δ, the form is therefore bounded below by
\[
 \int_1^L[4(z-1)|f'|²-C|f|²]dz.
\]
The comparison operator on the fixed interval has finite negative index with a regular quadratic-form condition at z=1 and imposed Dirichlet at L. Indeed the change to radial disk coordinate 2√(z−1) identifies its energy norm with a fixed two-dimensional radial H¹ form on a compact disk and the measure with radial L² measure; compact embedding gives finite negative count. We use the natural form at the regular-simple-horizon end, not imposing a new physical reflecting boundary. The comparison gives an upper bound independent of small δ at fixed L,ξ,\ell. Thus the actual nondegenerate layer contributes only O(1) to N_α as δ→0. This incorporates the region where the double-horizon AdS_2 approximation is not uniform.

## 4. The exact asymptotically-flat remainder contributes only bounded index

On the fixed region t≥t_0, p_\alpha is uniformly bounded below by a positive fraction of the positive p_{\alpha_e} for all sufficiently small δ. On a fixed finite interval up to a large X, it is uniformly regular and positive, while B_\alpha bounded below. Its Dirichlet negative index is uniformly finite by comparison to the usual finite-interval constant derivative form. At x≥X choose X large enough that p_\alpha≥c x² with a fixed c>0. For compactly supported R on the tail, the elementary weighted Hardy identity or square completion with f=x^{-1/2} gives \int x²|R'|²≥\frac14\int |R|². The negative part B_\alpha^− is ≤6ξ α_e/X⁴, so choose X sufficiently large to make it <c/4. This proves the actual far tail has nonnegative form. A Dirichlet cut at X costs at most one dimension, establishing the entire exterior beyond t_0 contributes only O(1) negative index for fixed t_0 (even when \ell=0). We have not neglected the asymptotically-flat scattering channel.

## 5. Physical count and consequences

Impose the two intermediate cuts at t=Lδ and t=t_0. The total physical negative index differs from the sum of the three regional indices by at most two. The horizon and far indices are nonnegative bounded quantities under the stated fixed cut choices. The logarithmic intermediate index therefore gives the exact asymptotic
\[
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\frac{N_\alpha}{\log(1/\delta)}
       =\frac{1}{\pi}\sqrt{\xi-\left(\frac14+
                                  \frac{\ell(\ell+1)}2\right)} }\qquad
 \xi>\xi_{BF}.
\]
Equivalently, because \alpha_e−α=(9/2)\delta²+O(\delta³),
\[
 \lim_{\alpha\uparrow\alpha_e}
 \frac{N_\alpha}{\log[1/(\alpha_e-\alpha)]}
   =\frac{1}{2\pi}\sqrt{\xi-\xi_{BF}} .
\]
In physical temperature units the same throat length is logarithmic in inverse normalized surface gravity: Mκ_H=F'_x(H)/2=p'(H)/(2H²)=2δ/H², so \log(1/\delta) differs from \log[1/(Mκ_H)] by a bounded constant. This is a count at fixed \ell and fixed positive supercritical coupling, not a uniform high-angular-momentum or coupling scaling theorem. For each such \ell the spherical degeneracy in m is external to the radial multiplicity and can be taken into account separately. Each negative radial eigenvalue is a genuine bound-state growing mode with the actual future horizon and infinity conditions. The result says the number of unstable modes becomes parametrically large, with coefficient fixed by the BF deficit and the true throat length; it should not be misread as their individual growth rates diverging (most can become very small), a nonlinear endpoint, or inevitable physical behavior outside the effective validity range.

## Verification boundary

KSWNearExtremalScalarModeCount.lean checks exact finite polynomial horizon split, actual simple-horizon slope and scaled lower-bound factors, logarithmic kinetic coefficient and supercritical count coefficient algebra. The actual index bracketing, uniform horizon and infinity control and spectral asymptotic above are analytic, not claimed kernel-checked. This is quantitative completion of the prior threshold theorem, no full build, no parameter sweep or source refutation.