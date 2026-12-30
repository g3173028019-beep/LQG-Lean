[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# When the number of real BF slabs grows WITH the heat limit

The preceding [positive cylinder calculation](cubical-bf-open-glued-closed.md) took the small parameter t→0 first at each fixed n, and was explicitly an iterated limit. Here is a genuine simultaneous comparison for the same family of cubic compact SU(2) cylinders. A finite soft-curvature law or even the entire original Ashtekar–Lewandowski product can survive, not just different densities on the flat moduli. These selected counterexamples do not rule out other consistent schemes and do not impose EPRL simplicity.

## A single rule for all paths

Take \(n\to\infty,\ t=t_n\downarrow0\), fix \(A,c>0\), use spatial stiffness \(\alpha_n=A/n\), temporal diffusivity \(\kappa_n=c/n\). Thus the *actual* spatial heat time per slab is \(s_n=nt_n/A\), the total temporal diffusion is \(ct_n\). Write \(S(g)=\sum_{i<j\le3}|\operatorname{Im}g_i\times\operatorname{Im}g_j|^2\), a continuous gauge-invariant polynomial of the three handle matrices; \(\sqrt S\) is Lipschitz in the standard compact group metric. Let \(U_s(g)=F_s(g)/K_s(1)^3\), \(0<U_s\le1\). This global scalar cancels from normalized open forms. For continuous gauge-invariant tests the exact product-kernel integral is the stationary three-link Brownian expectation
\[
 \mathbb E\!\left[\bar f(G_0)g(G_{ct})\,U_s(G_0)^{1/2}
       \prod_{j=1}^{n-1}U_s(G_{jct/n})\,U_s(G_{ct})^{1/2}\right]
\]
divided by the same expression with tests 1. The generator on each S³ factor is \(\Delta/4\). This follows from the *exact positive* semigroup; no independence of different BF plaquettes or successive BF-weighted states is assumed.

A useful uniform bound: let b_j be the trapezoidal weights \(1/2,1,\ldots,1,1/2\), summing to n. Then \(\prod U_s(G_j)^{b_j}\le\sum (b_j/n)U_s(G_j)^n\) by Jensen. Any event depending only on the relative Brownian increments (e.g. the maximal excursion) is independent of the state \(G_j\) at **each fixed slice**: \(G_j=G_0 B_j\), initial Haar is independent of the entire increment path and right multiplication preserves Haar. Thus even an exception only known to have probability o(1) contributes o(1) *relative to static weight* \(\int U_s^n\); multiplying an unweighted small probability by a rapidly growing normalization would not suffice. This is the particular Haar observation behind the ordinary matrix source ALRealBFCylinderStationaryMarks.

## When \(s_n\) has a finite limit

At fixed \(\sigma>0\) put
\[
 k(\sigma)=-\tfrac12\partial_\gamma^2\log K_\sigma(0)
  =\frac{\sum_{d=1}^\infty d^2(d^2-1)e^{-\sigma(d^2-1)/4}}
         {6\sum_{d=1}^\infty d^2e^{-\sigma(d^2-1)/4}}
  =-\tfrac23\partial_\sigma\log K_\sigma(1)>0 .
\]
Here the first argument refers to class angle 0, the last to the group identity. For \(s_n\to\sigma\in(0,\infty)\), the normalized open form is supported on the commuting moduli with angular density proportional to
\[
            \sinh^{-2}(2\sqrt{\Lambda D})\,d^3\theta,\qquad
 \Lambda=c A\,\sigma k(\sigma),\qquad D=\sum_i\sin^2\theta_i.
\]
For \(s_n\to0\), the same result holds with \(\Lambda=cA\). In particular changing how fast n grows can vary a physical continuous Wilson distribution even before flatness is lost.

Proof details. In a compact regular flat chart write the initial normal as \(\sqrt t\,z\), in the four normal components orthogonal to shared-axis changes. The rescaled compact Brownian motion started there over duration \(ct\) converges on continuous paths to Euclidean Brownian with generator \(c\Delta/4\) on the unit interval; the compact smooth chart and bounded time interval give tightness uniformly over compact basepoint and bounded z (equivalently scale the smooth local SDE). The averaged left-end/trapezoidal potential differs by o(1) from its continuous-time path integral since the rescaled paths are tight and n→∞. Uniformly for bounded rescaled paths,
\[
 \sum_j b_j\log U_{s_n}(G_j)\to
     -4A\sigma k(\sigma)D\int_0^1 |z+B_u|^2du .
\]
For \(\sigma>0\) this uses the uniform even Taylor expansion of the strictly positive compact heat kernel. For \(s_n\to0\), the periodized SU(2) heat kernel gives \(\log(K_s(\gamma)/K_s(0))=-\gamma^2/s+O(\gamma^2)+O(s^{-N}e^{-a/s}\gamma^2)\) in a fixed small-angle chart. The O(γ²) factor is essential when n grows quickly; it follows by taking the second derivative of the even image remainder, not by adding n unweighted image errors. The same expression holds for the limiting path with \(A\sigma k(\sigma)\) replaced by A. Broadly, \(-\log U_{s_n}\ge c_\sigma S\) for positive bounded s in a compact range by strict maximum and compactness, or \(\ge c'S/s_n\) for small s by the compact Gaussian bound and the local expansion.

Gaussian path integration in the four normal coordinates (equivalently the endpoint-integrated oscillator Mehler kernel, or the tridiagonal determinant already proved applied to Riemann partitions of the limiting quadratic action) and the axis volume D give the density above. To remove the normal cutoff, the stationary Jensen bound handles paths with large relative excursions just described. For paths displaced \(<M\sqrt t/2\), initial distance \(>M\sqrt t\) from the flat set keeps every slice outside the half-tube and the static chart Gaussian tails are \(O(e^{-cM^2})\) relative to the \(t^2\) normalization on regular patches. Paths entering a simultaneous-central neighbourhood are removed at cost \(O(\epsilon t^2)\) by the spatial shell proof and Jensen after excluding excursions \(>\epsilon\). These controls justify the finite-dimensional test and Gaussian limits without treating a singular central Hessian as nonsingular.

## The logarithmic switch to a nonflat physical Hilbert space

If instead \(s=s_n\to\infty\), set \(\epsilon_s=e^{-3s/4}\), \(L_n=n\epsilon_s\). There are **three different simultaneous limits** under the same per-step stiffness/time rule.
* \(L_n\to0\): all curvature suppression disappears and the open normalized form is exactly product Haar in the limit (on gauge-equivariant tests).
* \(L_n\to\eta\in(0,\infty)\): the limiting measure is \(e^{-8\eta S(g)}\,dg/\int e^{-8\eta S}dg\); it is strictly positive on all configurations, not supported on the commuting locus.
* \(L_n\to\infty\): the temporal motion is now negligible compared with the transverse width, and the limiting law is the bare spatial flat law \(d^3\theta/D\) with uniform axis. It is not the finite-\(\Lambda\) law in the previous paragraph.

In particular \(t_n=A[(4/3)\log n+\xi]/n\) yields the finite soft law with \(\eta=e^{-3\xi/4}\); taking \(t_n=A b(\log n)/n\) gives the bare flat law for \(0<b<4/3\) and product Haar for \(b>4/3\). The number \(4/3\) is the inverse of the first nonzero SU(2) group heat eigenvalue \(j(j+1)=3/4\) in these units. Every one of these paths has infinitely many layers and vanishing total temporal diffusion. The effect is produced by the genuine spatial face factor rather than an ad hoc penalization of curves.

**Why powers of the character-tail error cannot hide this transition.** Write \(\cos\gamma=\frac12\mathrm{tr}\,W\). Every spin obeys
\[
 0\le n+1-\chi_{n/2}(W)
     \le [n(n+1)(n+2)/3]\,(1-\cos\gamma).
\]
Indeed \(1-\cos(k\gamma)\le k^2(1-\cos\gamma)\) by the norm of the finite unit-complex geometric sum; sum the actual SU(2) weights \(k=-n,-n+2,\ldots,n\). The uniform bound at the identity is the content of stock ALCubicalBFUniformHeatDeficit. It yields, uniformly on the *whole* group including all near-flat directions,
\[
 -\log U_s(g)=8\,\epsilon_s\,S(g)\,[1+O(\epsilon_s)],\qquad s\to\infty .
\]
The kernel has a fundamental term \(4\epsilon_s\cos\gamma\); higher-spin deficits have common factor \(1-\cos\gamma\) and coefficients summing to \(O(e^{-2s})\). After division by the value at identity and taking logs, the relative estimate follows. A mere additive \(O(n\epsilon_s^2)\) would not establish the strong-penalty regime.

For finite \(L_n\) uniform small oscillation of the relative Brownian trajectory and compactness give the two claimed full-support laws directly. For \(L_n\to\infty\), \(t_nL_n=A s_n e^{-3s_n/4}\to0\), so the displacement scale \(\sqrt{t_n}\) is o(\(L_n^{-1/2}\)). Under the static tilted law the rescaled \(\sqrt{L_nS}\) is tight with tails uniformly \(O(e^{-cM^2})\), by the spatial T³ shell estimate (the ratio of static partition functions at stiffness L and L/2 stays bounded). Exclude relative excursions larger than \(o(1)/\sqrt{L_n}\) tending to infinity in units of \(\sqrt{t_n}\), using the stationary Jensen argument. On the remaining paths the Lipschitz bound for \(\sqrt S\) gives agreement of the time-averaged exponent with \(8L_n S(G_0)\) up to o(1) on every bounded rescaled sublevel; the tails follow by the same Jensen bound after a fixed decrease in cutoff. Thus the path weight may be replaced in normalized continuous tests by \(e^{-8L_n S(G_0)}\); the regular and singular chart estimates for T³ prove the last case.

**Physical readout.** Any contractible elementary face half-trace tends to 1 in the flat cases but to 1/4 under the Haar case (the actual SU(2) two-handle Schur moment). In the finite soft law its mean is strictly between those numbers: by symmetry it is \(1-(2/3)E_\eta S\), and \(dE_\eta S/d\eta=-8\,\mathrm{Var}_\eta S<0\); \(E_0 S=9/8\). At generic noncommuting Haar triples the gauge stabilizer is ±1, so all \(2j+1\) magnetic components of a single integral source survive in the physical fibre, versus one on the flat generic U(1) orbit. These are different null spaces/support strata or different observable measures, not percentages inferred from source volume. Positive integer-soft measures are of course equivalent to each other and Haar as measure classes; we distinguish their normalized Wilson forms, not fictitious inequivalence of their Borel representations.

**Proof boundary.** The character estimates and finite Gaussian precision identities are stock Lean kernels, not a Mathlib Brownian convergence proof. The concrete Haar-stationary marks source (ordinary pinned Mathlib) is uncompiled pending the collected dependencies. Brownian scaling, domination, the continuum oscillator integral and the actual joint limits are the analytical proof in this note.
