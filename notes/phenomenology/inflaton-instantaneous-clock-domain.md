[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original hybrid flat massive-inflaton LQC: instantaneous physical-clock domain varies and eigenstates are not Hilbert differentiable

CP13 independent established original matter model. Primary source Fernández-Méndez–Mena Marugán–Olmedo, [arXiv:1307.5222](https://arxiv.org/pdf/1307.5222), exact homogeneous densitized constraint Eq. (43), operator Ω0 Eq. (44) and exact rows (45)–(46); Sec. IV explicitly treats volume-initial-data and scalar-clock characterizations separately. Here analyze its original homogeneous massive field sector, without imposing a new interaction or substituting another quantization. We establish an obstruction to a naive common-domain instantaneous positive-frequency scalar clock. This is **not** a claim that the full constraint in ℓ²⊗L²(phi), the source's volume recurrence, or its perturbative treatment necessarily fails. Companion Lean records finite operator-difference and dispersion algebra; the domain and differentiability proofs are analytic.

## 1. The actual slice operator

Take source's positive semilattice v=4n, n≥1 (epsilon=4) and hbar=1, with actual volume V(v)=L v from its Eq. (39), L=2 pi gamma G sqrt(Delta). The exact homogeneous densitized equation from (43) is

    -∂_phi² Ψ=Theta(phi) Ψ,
    Theta(phi)= (3/(4pi G gamma²)) Ω0² - m² phi² V².

On this original semilattice, Eq. (46) has f_±(v)=pi gamma G sqrt(v(v±2)) on the positive tail, with the actual zero boundary at v=4 propagated consistently (the lowering product ends at v=0 and vanishes). Using Eq. (45), divide by a=12pi G to get the true scalar-clock slice matrix

    J_g ψ_n = (2-g)n² ψ_n - a_n ψ_(n+1) - a_(n-1) ψ_(n-1),
    a_n=(n+1/2)sqrt(n(n+1)), a_0=0,
    g(phi)=16 L² m² phi² / a.

This is counting-measure ell², since the source densitized kinetic representation uses the orthonormal v basis and the scalar has ordinary Schrödinger representation. The term is exact original scalar potential, not a hypothesized radiation source. We analyze any open scalar interval with

    0<g(phi)<4.

This range is the ordinary subcritical nonzero positive potential sector; it includes the small positive inflaton potential in the model. It excludes phi=0 (original massless-like slice), the critical g=4 threshold, and larger potential where a different tail alternative occurs.

## 2. Exact limit-circle slice result with constant tail phase

Fix 0<g<4 and one complex spectral parameter z. Let θ(g)=arccos(1-g/2)∈(0,pi). Then the actual recurrence at a large positive n is

    a_n ψ_(n+1) + a_(n-1) ψ_(n-1) = ((2-g)n²-z)ψ_n.

The two approximate columns u_n^±=n^-1 exp(±i θ n) give an exact discrete residual O(n^-1): indeed a_n=n²+n+O(1), a_(n-1)=n²−n+O(1), and
a_n n/(n+1)=n²+O(1), a_(n-1)n/(n-1)=n²+O(1). Their leading phase terms sum to 2cos θ n² u_n=(2-g)n² u_n; the remaining coefficient error including z is O(1) on the u_n scale. All constants are uniform on compact g intervals inside (0,4) and |z| bounded.

Use exact two-row state (ψ_n, ψ_(n-1)). Approximate basis matrix has entries O(n^-1), determinant of size 2|sin θ| n^-2 up to 1+o(1) and inverse entries O(n). The actual transfer residual after division by a_n is O(n^-3), so its matrix in this approximate basis is I+O(n^-2), summably close to identity. Its invertible ordered product converges. For every nonzero exact solution on a tail,

    ψ_n=n^-1[c_+ e^(i θ n)+c_- e^(-i θ n)+O(n^-1)],
    (c_+,c_-)≠(0,0).

The asymptotic error and coefficient bound are uniform over compact g,z ranges for solutions with uniformly bounded norm. To verify this, initialize at one fixed sufficiently large n; normalized solution's coordinates bounded by one, approximate inverse bounded there on the compact parameter set, and the uniform product estimate gives coefficient bounds and tail error. No uniformity at g=0,4 is asserted.

All solutions for nonreal z are ell², so every actual subcritical positive-potential slice is limit-circle with deficiency (1,1) on this half-line, while the original g=0 slice has its established essential self-adjointness. Each self-adjoint instantaneous extension has Hilbert-Schmidt resolvent by the same product-of-two-ell²-solutions Green-kernel argument as the earlier exact limit-circle packets. It has discrete real spectrum. Both signs are infinite: smooth widely separated low-momentum finite-support packets have negative tail diagonal -g n² dominating their O(n²/L²) kinetic contribution, while alternating-sign packets have positive leading (4-g)n². Thus the positive-frequency restriction is a genuine discrete slice spectrum but requires a boundary phase not contained in the original finite support rows.

This is a theorem about the instantaneous operator that would appear when treating a massive scalar as a clock, not about self-adjointness of the two-variable differential-difference full constraint. The latter is not obtained by simply taking an instantaneous extension for each phi and forgetting domain evolution.

## 3. No fixed self-adjoint domain across distinct nonzero potential values

For any g≠h in the subcritical interval, the maximal lattice operator domains satisfy the exact identity

    D_max(J_g) ∩ D_max(J_h) = { ψ in ell² : n² ψ in ell² }.

Proof: if both actual rows are in ell², their difference (h-g)n² ψ is ell², giving necessity. Conversely n² ψ in ell² implies each actual finite-band operator row is ell², since both shift coefficients grow as O(n²). Moreover every such vector belongs to the **minimal** domain of both operators: truncating at n≤M converges in the graph norm of either operator, from the same weighted norm control, including the one finite-shift boundary contribution.

For every self-adjoint extension the eigenfunctions just constructed are not in this weighted domain (their n^-1 standing-wave tails yield ∑n^4|ψ|² diverging). Thus for *any* chosen extensions A_g,A_h of the two instantaneous cores,

    D(A_g) ∩ D(A_h) = D(n²),

and these domains are not equal, since D(n²) is a proper subset of both. There is no common self-adjoint operator domain across two distinct subcritical scalar potential values; the natural common weighted finite-support closure is only a common symmetric restriction, not a graph core for either extended operator. This conclusion does not prohibit abstract nonautonomous wave evolution with more sophisticated moving domains, and by itself should not be invoked as a proof of failure of the full hybrid Dirac quantization.

The source authors note that the massive scalar is a more complicated clock and also provide the independent volume recursion. The result here specifies rigorously one actual complication for the exact homogeneous slice operator; one cannot just carry over the massless constant-domain square-root spectral construction without extra data.

## 4. Non-differentiability of any instantaneous eigenstate profile even with arbitrary extension choices

Fix phi0 ≠0 in the subcritical interior and a normalized instantaneous eigenvector ψ_0 at bounded real eigenvalue z_0. Consider any family of normalized instantaneous eigenvectors ψ_h at phi0+h, of any allowed family of self-adjoint extensions, with eigenvalues remaining in a bounded interval for small h (as they would in a putative local differentiable eigenbranch). No continuity of the boundary phases or amplitudes is assumed. If a differentiable eigenvector family through ψ_0 were to exist, it would in particular have bounded eigenvalues in the usual spectral-branch interpretation. We prove the uniform lower bound

    ||ψ_h-ψ_0|| ≥ c sqrt(|h|)

for all sufficiently small nonzero h, even if one tries to adjust overall phases or the extension.

From the actual tail phases in part 2, put delta=θ(g(phi0+h))-θ(g(phi0)). Since g'≠0 and θ'(g)=1/(2 sin θ) finite nonzero at phi0, delta=const*h+O(h²), const≠0. The initial eigenstate has at least one nonzero tail coefficient c_±. The comparison state's coefficients d_± can vary arbitrarily subject to the previously proved uniform bounds. Examine only the block n between 1/|delta| and 2/|delta|. On it the difference, up to uniformly O(n^-2), is

    n^-1 ( e^(i θ0 n)[c_+-d_+ e^(i delta n)]
         + e^(-i θ0 n)[c_--d_- e^(-i delta n)] ).

Let x=|delta| n in [1,2] and sigma=sign(delta). Dividing its squared block norm by |delta|, the nonoscillating two pieces tend to

    ∫_1^2 x^-2 (
       |c_+-d_+ exp(i sigma x)|²
      +|c_--d_- exp(-i sigma x)|² ) dx,

uniformly for bounded d_± (Riemann sum of uniformly smooth functions). The mixed cross term has an additional exp(2i θ0 n), with θ0∈(0,pi) fixed, so its partial sums are uniformly bounded by the geometric series estimate; summation by parts makes its normalized contribution o(1). The uniformly O(n^-2) remainders give o(1) at this scale as well. On any fixed interval of positive length, a nonzero constant cannot equal a scalar multiple of exp(i sigma x) identically. More quantitatively, the distance in weighted L²[x^-2 dx] from the constant function 1 to the one-dimensional span of that exponential is strictly positive by strict Cauchy–Schwarz. Thus the displayed integral has a strictly positive lower bound proportional to |c_+|²+|c_-|², independent of the choices of d_± and sigma. This establishes the claimed sqrt(|h|) norm lower bound. The result allows arbitrary rephasing because it optimized over all d_±.

Consequently no such normalized instantaneous positive eigenstate branch can be differentiable as an ell² vector across a generic nonzero subcritical scalar-potential change. An adiabatic projection onto a single instantaneous eigenstate, if attempted, cannot use a finite Hilbert-space derivative/Berry connection as though the tail phase did not change. This is stronger than noting different extension spectra; it is an observable norm obstruction arising from the source's actual infinite lattice.

## 5. Physical limits

Each fixed instantaneous eigenstate also has original volume-probability measure with dyadic main term of order n^-2, so its positive V^p moments are finite iff p<1; p=1 has logarithmic divergence. The mixed oscillatory part is lower order by a geometric partial sum bound. But these are instantaneous auxiliary spectral states, not automatically full evolving physical solutions of the original two-variable constraint; no claim about all massive inflaton wavefunctions or their exact physical volume expectation is justified from this alone.

A scalar-dependent square-root factorization of the second-order constraint would in general include its derivative term, so the standard massless positive-frequency construction is not rendered valid just by taking the positive slice spectrum. Our theorem isolates a precise additional infinite-volume/domain obstruction for this original massive model, even in local subcritical scalar intervals away from turning points of the classical clock. The independent volume-initiated recurrence or another rigorous nonautonomous treatment may still define physical states; no blanket refutation of the paper or hybrid perturbation scheme is made.

Finite Lean verifies only the source diagonal parameter relation, subcritical dispersion sign and algebraic cancellation. The controlled transfer, extension-domain identity, and norm lower bound are analytical consequences of the exact original slice operator.
