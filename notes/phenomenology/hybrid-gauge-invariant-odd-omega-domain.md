[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original gauge-invariant massive hybrid LQC odd MS coefficient: no nonzero finite-volume operator probes, and actual nonfinite domain vectors

Continue the exact original even-coefficient domain result in [hybrid-gauge-invariant-massive-inverse-omega-threshold.md](hybrid-gauge-invariant-massive-inverse-omega-threshold.md). Now treat the separate genuine **odd** coefficient of [arXiv:1503.03907v2, Eq. (61a)](https://arxiv.org/html/1503.03907v2#S6),
\[
\vartheta_o=\frac{4}{l_0}\sqrt{12\pi G}\gamma m^2\,\phi\,V^{2/3}Q^{-1/2}\Lambda_0 Q^{-1/2}V^{2/3}.
\]
Here \(Q=\Omega_0^2=cJ_0\) and \(\Lambda_0\) is exactly the author's step-four holonomy version of (58). We show that its central inverse sandwich acts on every finite geometry source, but its final physical volume factor cannot act on any nonzero one. We also give an infinite-dimensional family in its actual operator domain, with generally nonfinite geometry support. This is not a paper contradiction: the paper asserts dense definition but does not assert every finite-volume probe is in these domains. The dense graph core and selfadjoint realization of the full signed coupled constraint remain to establish.

## 1. Actual first-difference coefficient and the sandwiched domain

Use the same actual positive \(v=4n\) semilattice, \(V_n=V_*n\), \(c=V_*^2/(4\Delta)\), \(n\ge1\). Write \(\chi_n=\sqrt n f_n,\ \chi_0=0\), and \(w_n=n+1/2\) for bond weights. The double-length holonomy in (61a) gives exactly, with the sign convention \(\sin(2b)=i(N_{-4}-N_4)/2\),

\[
(\Lambda_0 f)_n=i\sqrt c\,\sqrt n(\chi_{n+1}-\chi_{n-1}).
\]

It is symmetric on the true finite geometry core. From \(|u+v|^2\le2(|u|^2+|v|^2)\) on adjacent differences and the exact two-row edge count, including \(k=0\),
\[
\|\Lambda_0 f\|^2
\le2c\sum_{k\ge0}(2k+1)|\chi_{k+1}-\chi_k|^2
=4\langle f,Qf\rangle .
\]

The genuine essentially selfadjoint geometric \(Q\), with the finite core also a form core, therefore has \(D(Q^{1/2})\subset D(\overline{\Lambda_0})\); the bound extends there. We use this symmetric closure and its actual row, not a different first derivative. Put
\[
R=\overline{\Lambda_0}Q^{-1/2}\quad\hbox{on }D(Q^{-1/2}).
\]
As \(Q\) is injective, this \(R\) has a bounded extension of norm at most 2. Moreover for \(h\in D(\overline{\Lambda_0})\), symmetry and the bounded functional \(g\mapsto \langle h,Rg\rangle\) on \(D(Q^{-1/2})\) prove that \(\overline{\Lambda_0}h\in D(Q^{-1/2})\), with \(Q^{-1/2}\overline{\Lambda_0}h=R^*h\). Thus the actual central sandwich
\[
S=Q^{-1/2}\overline{\Lambda_0}Q^{-1/2}
\]
is defined on all \(D(Q^{-1/2})\) in its displayed factor order. In particular it acts on every finite geometry input, by the exact spectral threshold result in the previous packet. It is symmetric there. The remaining question is its **actual outer \(V^{2/3}\)** domain, not the formal existence of these central matrix elements.

## 2. True geometry resolvent near and away from threshold

The actual \(J_0\), including its grounded left endpoint, has regular column \(u_\sigma(n)=P_{n-1}(-\sigma^2)\), at spectral energy \(-\sigma^2\). Reuse the original complex threshold-tail construction in [lqc-massless-original-zero-momentum-threshold.md](lqc-massless-original-zero-momentum-threshold.md), §4, on a small disk \(|\nu|<\delta<1/8\). There the exact fundamental columns in the \(\chi\) coordinate are corrected versions of \(\cos(\nu\log n)\) and \(\sin(\nu\log n)/\nu\). Their normalized transfer defect is \(O(n^{-3+2\delta}(1+\log n)^2)\), uniform on compact parameter disks. The tail product differs from the identity by \(O(n^{-2+2\delta}(1+\log n)^2)\), and its adjacent change by \(O(n^{-3+2\delta}(1+\log n)^2)\). Multiplication by the approximate two-row matrix and taking a neighboring difference gives respectively
\[
O(n^{-2+3\delta}(1+\log n)^3),\qquad
O(n^{-3+3\delta}(1+\log n)^3)
\]
in the \(\chi\) coordinate. This explicitly preserves the neighboring estimate at complex \(\nu\), not just the values at real \(\nu\).

For real \(0<\sigma\le\sigma_0<\delta\), take the appropriate analytic combination of those columns at \(\nu=i\sigma\) to obtain the exact decaying solution \(d_\sigma(n)\), normalized by
\[
\sqrt n d_\sigma(n)=n^{-\sigma}+O(n^{-2+3\delta}(1+\log n)^3).
\]
Its centered neighboring difference, multiplied by \(n\), is
\[
n\big[\sqrt{n+1}d_\sigma(n+1)-\sqrt{n-1}d_\sigma(n-1)\big]
=-2\sigma n^{-\sigma}+O(n^{-2+3\delta}(1+\log n)^3).
\]
The Wronskian \(W_\sigma=w_n(\chi^u_{n+1}\chi^d_n-\chi^u_n\chi^d_{n+1})\) is analytic near \(\sigma=0\). At 0 the normalized decaying-limit solution has \(\chi^d_n=1\), and \(\chi^u_n=h_n=\sum_{k=1}^n(2k-1)^{-1}\); thus \(W_0=1/2\). Shrink \(\sigma_0\) so its denominator is bounded away from zero. This gives the true Green resolvent
\[
\mathcal R_\sigma(n,m)=(J_0+\sigma^2)^{-1}_{nm}
=\frac{u_\sigma(\min(n,m))d_\sigma(\max(n,m))}{W_\sigma}.
\]

We require high-\(\sigma\) estimates without assuming uniform large-frequency Jost expansion. The actual tridiagonal \(J_0\) has negative offdiagonal and nonnegative quadratic form. Finite Dirichlet resolvents have nonnegative entries by the positive heat semigroup (shift the negative generator by a sufficiently large scalar on each finite interval and expand its exponential). Their strong resolvent convergence holds by the genuine common finite core and ESA of the actual source. Thus the full resolvent and each grounded right-tail Dirichlet resolvent have nonnegative entries. The latter is also essentially selfadjoint by the same unchanged limit-point tail. These resolvents are entrywise decreasing in \(\sigma>0\), by the positive resolvent identity.

For \(M\) beyond the support of a finite source \(f\), the solution \(\mathcal R_\sigma(n,m)\) for \(m\le M<n\) is exactly \(r_\sigma(n)\mathcal R_\sigma(M,m)\), where \(r_\sigma(M)=1\) and the right-tail homogeneous solution \(r_\sigma\) is obtained by applying the right Dirichlet resolvent to the fixed positive boundary source at \(M+1\). Uniqueness is by the actual limit-point domain; \(r_\sigma\le r_{\sigma_0}\) when \(\sigma\ge\sigma_0\). In particular \(\chi^\sigma_n=\sqrt n r_\sigma(n)\le C n^{-\sigma_0}\). The genuine equation outside \(M\) gives
\[
F_n-F_{n-1}=-(\sigma^2/n)\chi^\sigma_n,\qquad
F_n=w_n(\chi^\sigma_n-\chi^\sigma_{n+1}).
\]
This flux is decreasing, and must be nonnegative: a negative flux would force \(\chi^\sigma_n\) to grow at least logarithmically by the divergent bond resistance, contradicting \(r_\sigma\in\ell^2\). Summing the nonnegative drops from \(\lfloor n/2\rfloor\) to \(n-1\) bounds \(F_n\le C\chi^\sigma_{\lfloor n/2\rfloor}\) for sufficiently large \(n\), as the sum of inverse weights over that interval is bounded below by a positive constant. The same estimate for \(F_{n-1}\) controls the centered difference. The resolvent norm \(\le\sigma^{-2}\) then gives both the uniform bounds
\[
\left|\sqrt n(\mathcal R_\sigma f)_n\right|+
n\left|\sqrt{n+1}(\mathcal R_\sigma f)_{n+1}
       -\sqrt{n-1}(\mathcal R_\sigma f)_{n-1}\right|
\le C_f\sigma^{-2}n^{-\sigma_0}.
\]
We have used no fictitious finite right boundary as the physical operator. If \(M\) is strictly beyond the source support, the factor \(\sigma^{-2}\) improves to \(C_f\sigma^{-4}\): apply \(\mathcal R_\sigma f=\sigma^{-2} f-\sigma^{-2}\mathcal R_\sigma J_0 f\) at the fixed boundary component \(M\), and then the same monotone right normalized comparison. This stronger high-energy bound will also permit the square-root rather than inverse-square-root integral below.

## 3. Actual inverse sandwich has a forced logarithmic physical-volume tail

For any nonzero finite geometry source \(f\) set \(y=Q^{-1/2}f\) and \(z=\overline{\Lambda_0}y\). Let \(F(\nu^2)=(Uf)(\nu)=\sum P_{n-1}(\nu^2)f_n\), a nonzero polynomial. Its first nonzero Taylor coefficient has a finite order \(r\ge0\), say \(F(-\sigma^2)=a\sigma^{2r}+O(\sigma^{2r+2})\), \(a\ne0\). The exact inverse-square-root integral is
\[
 y=\frac{2}{\pi\sqrt c}\int_0^\infty\mathcal R_\sigma f\,d\sigma .
\]
It converges in Hilbert norm: the exact density \(\mu(\nu)\sim(8/\pi)\nu^2\) and finite polynomial imply \(\|\mathcal R_\sigma f\|=O(\sigma^{-1/2})\) near 0, and \(O(\sigma^{-2})\) at infinity. Thus component integration and finite centered differences are legitimate.

For \(n\) beyond the fixed support, insert the original resolvent of §2 and its neighboring estimate. With \(x=\log n\), the interval \((0,\sigma_0)\) contributes to \(\sqrt n z_n\) exactly its Laplace leading integral
\[
 \frac{2i}{\pi}\int_0^{\sigma_0}
    (-2\sigma)e^{-\sigma x}\frac{F(-\sigma^2)}{W_\sigma} \,d\sigma
\]
up to a superpolynomial-in-\(x\) error, since the true neighboring Jost error is a negative power of \(n\) times powers of \(\log n\). The high-\(\sigma\) contribution is \(O(n^{-\sigma_0})\) by the preceding uniformly integrable bound. Consequently the actual physical source \(z\) has
\[
\sqrt n z_n = C x^{-2r-2}+O(x^{-2r-3}),\qquad
C=-\frac{8 i a}{\pi}\Gamma(2r+2)\ne0 .
\]
This holds including all finite sources neutral to any finite number of threshold derivatives. Merely canceling the first threshold charge of the even coefficient cannot eliminate this tail.

To derive the necessary nonanalyticity in the actual spectral transform, use the same true real regular column on \(|\nu|\le\sigma_0\), in the normalized form
\[
 P_{n-1}(\nu^2)=n^{-1/2}\big[A_C(\nu^2)\cos(\nu x)
       +A_S(\nu^2)\sin(\nu x)/\nu+E_n(\nu)\big],
\quad A_S(0)=1/2.
\]
The coefficients are analytic in \(\nu^2\); the uniform complex tail bound above gives an analytic, normally summable contribution from \(E_n\) when paired with \(z\). For real \(\nu>0\), the remaining exact transform series is absolutely convergent by \(\sqrt n z_n=O(x^{-2r-2})\), locally uniformly away from zero, so it really is the spectral representative (finite truncations also converge in spectral Hilbert norm).

The cosine part has Taylor moments through \(\nu^{2r}\) by absolute convergence of \(\sum_n |\sqrt n z_n|x_n^{2r}/n\). For the sine part subtract the finite Taylor polynomial of \(\sin(\nu x)/\nu\) through \(\nu^{2r-2}\), with no subtraction if \(r=0\). On \(x\le1/\nu\), the next term is \((-1)^r\nu^{2r}x^{2r+1}/(2r+1)!\). Pairing with the actual tail and discrete harmonic measure \(1/n\) gives
\[
\sum_{n:\,1\ll x_n\le1/\nu}\frac{x_n^{2r+1}}{n}\sqrt n z_n
=C\log(1/\nu)+O(1);
\]
the \(O(x^{-2r-3})\) tail contributes an absolutely summable remainder and \(\sum 1/(n\log n)\) is the elementary integral comparison. The next Taylor term gives \(O(\nu^{2r+2}\sum_{x\le1/\nu}x/n)=O(\nu^{2r})\). On \(x>1/\nu\), the sine bound \(1/\nu\) and the tails of all subtracted Taylor polynomials give \(O(\nu^{2r})\). The resulting actual spectral function therefore satisfies, on the positive real frequency side,
\[
 (Uz)(\nu)=\sum_{j=0}^{r-1}c_j\nu^{2j}
 +\frac{(-1)^r C}{2(2r+1)!}\nu^{2r}\log(1/\nu)+O(\nu^{2r}).
\]
The logarithmic coefficient is nonzero for every nonzero finite \(f\). This is an exact physical spectral threshold consequence of the true resolvent and its high-energy bounds, not a continuum \(|k|^{-1}\partial |k|^{-1}\) toy.

Now \(w=Sf=Q^{-1/2}z\in\ell^2\) by §1, with \(Uz=\sqrt c\,\nu Uw\) for real \(\nu>0\). If \(w\) belonged to \(D(V^a)\) for any \(a>0\), the previous true-volume analyticity theorem [lqc-massless-original-positive-volume-domain-clock.md](lqc-massless-original-positive-volume-domain-clock.md), §2, would make \(Uw\) an even analytic representative on a strip about zero. Equivalently, the exact complex-column bound \( |P_{n-1}(\nu^2)|\le C n^{-1/2+\delta}(1+\log n)\) on a sufficiently small compact complex disk, with \(\delta<a\), proves uniform convergence of \(\sum_n P_{n-1}w_n\) by Cauchy–Schwarz with \(\|V^aw\|\). Then \(\sqrt c\,\nu Uw\) would be analytic at zero, contradicting the nonzero logarithmic term (after the lower Taylor coefficients, division by \(\nu^{2r}\) cannot stay bounded). Thus
\[
 \boxed{\quad f\in c_{00},\ f\ne0 \quad\Longrightarrow\quad
 S f\notin D(V^a)\ \ \text{for every }a>0.\quad}
\]

In particular the complete volume sandwich \(A=V^{2/3}S V^{2/3}\) intersects finite geometry input support only at zero. Multiplication by the true scalar \(\phi\) and nonzero prefactor \(m^2\) do not repair it on finite-volume scalar Schwartz inputs: for almost every \(\phi\ne0\) with nonzero finite geometry vector, the same result applies, and Tonelli gives infinite squared norm of the putative output. This also excludes an operator interpretation on such finite inputs solely from finite matrix elements between other finite tests, since those tests would force the same component values as the displayed sandwich. The \(m=0\) odd coefficient itself vanishes; no obstruction is claimed for that degenerate coefficient.

## 4. An actual nonfinite operator-domain construction, not a collapse to a zero domain

The obstruction in §3 does not imply the original coefficient has no operator domain. Here construct infinitely many nonfinite input vectors in it, without imposing a new cutoff or changing its inverse. Take any finite geometry \(w\) and \(z=Q^{1/2}w\). The actual square-root formula
\[
 z=\frac{2\sqrt c}{\pi}\int_0^\infty (I-\sigma^2\mathcal R_\sigma)w\,d\sigma
\]
converges in norm (bound \(\|w\|\) near zero, \(\|J_0w\|\sigma^{-2}\) at infinity). Beyond the initial support it becomes the resolvent integral with multiplier \(-\sigma^2\); use the improved high-\(\sigma\) bound with \(M\) strictly above the support and the same small-\(\sigma\) Jost estimates. It gives
\[
 \sqrt n z_n=O(x^{-3}),\qquad
 n(\sqrt{n+1}z_{n+1}-\sqrt n z_n)=O(x^{-4})
\]
for large \(n\). The latter follows also directly with the one-sided version of the same neighboring estimate. Set \(d_n=z_n/(i\sqrt c\sqrt n)\); then
\[
|d_n|=O((n x^3)^{-1}),\qquad |d_{n+1}-d_n|=O((n^2x^3)^{-1}).
\]
Thus the scalar linear functional \(\sum_{n\ {\rm odd}}d_n\) is well-defined on every finite \(w\). Restrict \(w\) by exactly this one condition, \(\sum_{n\ {\rm odd}}d_n=0\); the kernel within the finite inputs has codimension at most one, hence is infinite dimensional.

Define the true inverse-Λ reduced coordinate by the two parity tails
\[
\chi_n=-\sum_{\substack{k>n\\k-n\ {\rm odd}}}d_k,\qquad h_n=\chi_n/\sqrt n,\ n\ge1.
\]
The condition above is precisely \(\chi_0=0\); both parity sums at infinity have been selected to decay. These tails give the exact recurrence \(\chi_{n+1}-\chi_{n-1}=d_n\), never discarding the real lower volume row. They obey \(\chi_n=O(x^{-2})\), hence \(h\in\ell^2\). The difference of successive parity tails is their alternating sum, whose norm is bounded by the sum of the first differences of \(d_k\) from \(n+1\) onward after pairing adjacent terms. Thus \(\chi_{n+1}-\chi_n=O((nx^3)^{-1})\), and \(\sum(n+1/2)|\chi_{n+1}-\chi_n|^2<\infty\). Approximate by finite volume cutoffs that taper linearly from \(N\) to \(2N\); the extra energy from the slope is \(O((\log N)^{-4})\) and the original ℓ² and weighted-gradient tails tend to zero. This proves \(h\in D(Q^{1/2})\) on the **actual form core**, not just a formal endpoint criterion. The extended difference bound of §1 and the exact row give \(\overline{\Lambda_0}h=z=Q^{1/2}w\).

Take \(f=V^{-2/3}Q^{1/2}h\). This is an actual Hilbert vector in \(D(V^{2/3})\), since \(V^{-2/3}\) is bounded at the physical minimum volume. By injectivity of \(Q\) and exact spectral inverses,
\[
 Q^{-1/2}V^{2/3}f=h,\qquad
 Q^{-1/2}\overline{\Lambda_0}h=w,\qquad
 A f= V^{2/3}w.
\]
The last output is finite. Nonzero \(w\) forces nonzero \(f\), and §3 proves such \(f\) is not finite-volume-support. Hence the above infinite-dimensional family in the **literal ordered operator domain** is genuine and nontrivial. Tensoring with scalar Schwartz profiles preserves the scalar multiplier and would also preserve the scalar differentiation in the symmetric \(\phi\pi_\phi\) factor of the original constraint, considered by itself. No claim is made that these vectors are simultaneously in all other coefficient domains, that this family is graph- or norm-dense, or that they are physical zero states of the coupled constraint.

This addresses the actual original odd and even operator definitions separately. In the odd case the naïve finite-grid operator core is now ruled out even when the central inverse operators are genuine and bounded-composition estimates succeed. The original full signed MS constraint requires a different common domain; the Fock representation or Born–Oppenheimer expectation value alone cannot settle that. The companion Lean leaf verifies the exact local squared-difference estimate, the genuine bond weights, and the parity inversion arithmetic; the spectral and domain arguments are analytic.
