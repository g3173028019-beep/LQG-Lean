[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive gauge-invariant MS operators: weighted inverse-sandwich obstruction and trivial literal separate-term common domain

Extend the [actual odd coefficient proof](hybrid-gauge-invariant-odd-omega-domain.md) of [arXiv:1503.03907v2, Eqs. (59),(61a–c)](https://arxiv.org/html/1503.03907v2#S6) from finite input support to any source with any positive physical-volume moment. We prove that the true \(S=Q^{-1/2}\Lambda_0Q^{-1/2}\) maps no nonzero such source to another positive-volume-moment vector. Therefore the massive odd coefficient's literal domain and the even coefficient's explicit independent local \(V^{4/3}(1-8\pi G\phi^2/3)\) term's domain have **zero intersection** on the original positive \(\varepsilon=4\) geometric sector. The critical step is controlling the entire genuine high spectral resolvent integral in a small positive-volume-weight norm; an infrared asymptotic alone does not give the result.

This is a restriction on the separate products as actually ordered and on their common Hilbert operator domain, not a theorem that every possible closed form or simultaneous joint realization of the signed complete constraint is impossible. The primary paper separately asserts dense definition of the coefficients, which does not by itself settle this simultaneous domain issue.

## 1. Actual source and analytic input

Keep \(J=J_0\), \(Q=cJ\), \(V_n=V_*n\), and \(\chi_n=\sqrt n f_n,\ \chi_0=0,\ w_n=n+1/2\). The actual source is
\[
 (J f)_n=\sqrt n\left[w_n(\chi_n-\chi_{n+1})+w_{n-1}(\chi_n-\chi_{n-1})\right],
\quad
 (\Lambda_0f)_n=i\sqrt c\,\sqrt n(\chi_{n+1}-\chi_{n-1}).
\]
Use the already established exact selfadjoint \(J\) with common finite geometry core and energy \(\sum w_n|\chi_{n+1}-\chi_n|^2\). In particular the actual closed symmetric \(\Lambda_0\) has the bound \(\|\Lambda_0 h\|\le2\sqrt c\,\|\sqrt J h\|\) on \(D(\sqrt J)\).

Take \(f\ne0\) with \(f\in D(V^a)\), for any \(a>0\). The actual spectral transform \(F(\nu^2)=(Uf)(\nu)\) in the exact dual Hahn density \(\mu(\nu)=8\nu^3/\sinh(\pi\nu)\) is an even analytic function on a strip about the real axis: this is the true volume moment criterion of [lqc-massless-original-positive-volume-domain-clock.md](lqc-massless-original-positive-volume-domain-clock.md), proved by the genuine complex-column bounds and weighted Cauchy–Schwarz, not an independently transformed continuum profile. It cannot vanish to infinite order at zero: by analyticity on the connected strip it would vanish identically, contradicting the exact unitary. Write \(F(-\sigma^2)=b_r\sigma^{2r}+O(\sigma^{2r+2})\), for some integer \(r\ge0,\ b_r\ne0\).

The exact density near zero implies \(f\in D(Q^{-1/2})\); at infinity this inverse multiplier is bounded. The central sandwich acts there by the previous result. For the inverse-square-root integral, \(\|(J+\sigma^2)^{-1}f\|=O(\sigma^{-1/2})\) as \(\sigma\downarrow0\): for small \(\nu\) use boundedness of \(F\) and the quadratic weight, and away from zero use the uniform spectral multiplier bound. The high tail has the norm bound \(\sigma^{-2}\|f\|\). Thus the ordinary Hilbert Bochner representation is valid.

## 2. Complete original high spectral inverse preserves a small volume moment after the genuine Λ

Set \(\mathcal R_\sigma=(J+\sigma^2)^{-1}\). Fix a sufficiently small \(\sigma_0>0\) within the genuine small complex Jost disk of the preceding packet. We claim
\[
 \Lambda_0\int_{\sigma_0}^\infty \mathcal R_\sigma\,d\sigma
\quad\text{maps }D(V^s)\text{ boundedly into }D(V^s)
\]
in the \(V^s\) norm for some \(s\in(0,\min(a,1)]\). All integrals here are on the original selfadjoint geometry, not a finite spin cutoff. Without weights the claim follows from \(\sqrt J\int_{\sigma_0}^L\mathcal R_\sigma\,d\sigma\), whose spectral multiplier is bounded by \(\pi/2\) uniformly in \(L\), then strong convergence by dominated spectral calculus and the genuine \(\Lambda_0\) bound.

For a uniform weighted estimate take bounded invertible multiplication \(W_N(n)=\exp(s h_N(\log n))\), where \(h_N(x)=x\) up to \(\log N\), becomes constant beyond \(\log N+1\), and has uniformly bounded first and second derivatives with \(0\le h_N'\le1\) and \(0\le h_N(x)\le x\) for \(x\ge0\). It can be chosen smooth with these properties by fixing a single translated smooth taper of its derivative and integrating. Then \(W_N(n)\to n^s\) for each \(n\). On the genuine finite core,
\[
 W_N J W_N^{-1}=J+K_{s,N}.
\]
For \(n\ge2\), put \(A_n^+=w_n(1-W_N(n)/W_N(n+1))\) and \(A_n^-=w_{n-1}(1-W_N(n)/W_N(n-1))\). Direct conjugation of the actual rows gives
\[
 (K_{s,N} f)_n=\sqrt n\left[
 A_n^+(\chi_{n+1}-\chi_n)+A_n^-(\chi_{n-1}-\chi_n)
 +(A_n^++A_n^-)\chi_n\right].
\]
The same holds at \(n=1\) with \(\chi_0=0\) and, for example, \(W_N(0)=1\). The key cancellation is *between* the two first differences: 
\[
 |A_n^\pm|\le C s,\qquad |A_n^++A_n^-|\le C s/n,\qquad 0<s\le1,
\]
uniformly in \(N\). Indeed \(\ell(x)=h_N(\log x)\) has \(|\ell'(x)|\le1/x,\ |\ell''(x)|\le C/x^2\); expanding \(1-e^{\mp s(\ell(n\pm1)-\ell(n))}\) gives the leading opposite \(s\ell'\) terms, weighted difference \(O(s/n)\), and quadratic residual \(O(s^2/n)\). The first row directly meets the displayed estimates with a fixed constant. Therefore the actual edge energy controls this true conjugation perturbation:
\[
 \|K_{s,N} f\|\le C s(\|\sqrt J f\|+\|f\|).
\]
In particular it is relatively \(J\)-bounded with arbitrarily small relative coefficient and extends from the genuine common core to \(D(J)\); the closed operator \(J+K_{s,N}\) there has the finite core as graph core. This follows directly from the relative bound with coefficient \(<1\), so \(J\) and \(J+K_{s,N}\) have equivalent graph norms and closedness follows by a Cauchy sequence argument. On the other hand the bounded similarity \(W_N J W_N^{-1}\) is closed and has the same core because \(W_N\) and its inverse preserve finite support. Their equality on that core therefore proves the actual closed operator identity, including its domain. No assertion of selfadjointness of the nonunitary conjugation is used.

The true odd first derivative also has
\[
 W_N\Lambda_0 W_N^{-1}=\Lambda_0+L_{s,N}\quad\text{on }D(\sqrt J)
\]
with \(\|L_{s,N}\|\le C s\). This is the immediate weighted row difference: each link coefficient is \(O(n)\) and its ratio error \(O(s/n)\). The bounded \(W_N\) and inverse preserve \(D(\sqrt J)\) by the energy identity (bounded value and bounded weighted first differences). Hence the identity extends by form-core approximation to that domain.

For \(\sigma\ge\sigma_0\), the spectral bound \(\|\sqrt J\mathcal R_\sigma\|\le1/(2\sigma)\) gives
\[
 \|K_{s,N}\mathcal R_\sigma\|\le C s(1/\sigma+1/\sigma^2).
\]
Choose \(s>0\) sufficiently small in terms of fixed \(\sigma_0\), with \(s\le a\), so this is at most \(1/2\) for every \(N,\sigma\ge\sigma_0\). The actual bounded similarity resolvent is then
\[
 W_N\mathcal R_\sigma W_N^{-1}
 =\mathcal R_\sigma(I+K_{s,N}\mathcal R_\sigma)^{-1}.
\]
Thus using the genuine \(\Lambda_0\) bound,
\[
 \left\|\Lambda_0(W_N\mathcal R_\sigma W_N^{-1}
 -\mathcal R_\sigma)\right\|
 \le C s\,\sigma^{-1}(\sigma^{-1}+\sigma^{-2}),\qquad
 \|L_{s,N}W_N\mathcal R_\sigma W_N^{-1}\|\le C s\sigma^{-2}.
\]
These are integrable over the *whole* high-\(\sigma\) interval. On each finite interval \([\sigma_0,L]\), the true conjugation identity applied under the integral shows that
\[
 W_N\Lambda_0\int_{\sigma_0}^L\mathcal R_\sigma\,d\sigma\,W_N^{-1}
 -\Lambda_0\int_{\sigma_0}^L\mathcal R_\sigma\,d\sigma
\]
is bounded uniformly in \(L,N\) by the above integrated errors. Passage to \(L=\infty\) is rigorous: the unweighted operators converge strongly by the spectral multiplier and the true \(\Lambda_0\) form bound, while for each \(N\) the similarity is bounded. The common bound then gives \(\|W_N z_{\rm hi}\|\le C\|W_N f\|\), where
\[
 z_{\rm hi}=\frac{2}{\pi\sqrt c}\Lambda_0\int_{\sigma_0}^\infty\mathcal R_\sigma f\,d\sigma .
\]
Since \(W_N(n)\le n^s\), Fatou's lemma on the actual volume lattice proves \(z_{\rm hi}\in D(V^s)\). Thus its spectral transform is even analytic about zero by the same actual volume-moment theorem. This controls the entire high geometry part and forbids it from secretly canceling a low-frequency logarithm.

## 3. Low spectral inverse for the unrestricted weighted source

For \(0<\sigma\le\sigma_0\), take the exact original Green formula of the preceding packet, with regular \(u_\sigma(n)=P_{n-1}(-\sigma^2)\), decaying \(d_\sigma(n)\sim n^{-1/2-\sigma}\), and \(W_\sigma\to1/2\). Choose the uniform complex-tail exponent \(\delta<\min(a/4,1/8)\), and shrink \(\sigma_0<\delta\) if needed. The actual uniformly controlled columns, including their neighboring differences in the \(\chi\) coordinate, obey
\[
 |\sqrt n u_\sigma(n)|+|\sqrt n d_\sigma(n)|\le C n^\delta(1+\log n),
\quad
 n\,|\Delta(\sqrt n u_\sigma(n))|+
 n\,|\Delta(\sqrt n d_\sigma(n))|\le C n^\delta(1+\log n).
\]
Both follow from the explicit uniform true transfer correction described in the odd-coefficient packet, not from a separate assumed tail.

The exact Green split for the entire weighted source is
\[
 \sqrt n(\mathcal R_\sigma f)_n
 =\frac1{W_\sigma}\left[
 (\sqrt n d_\sigma(n))\sum_{m\le n}u_\sigma(m)f_m+
 (\sqrt n u_\sigma(n))\sum_{m>n}d_\sigma(m)f_m\right].
\]
The sums converge absolutely by the actual weighted \(f\) norm, uniformly in the small \(\sigma\) range. Their tails from \(m>n\) have bound \(C_f n^{-a+\delta}(1+\log n)\) by weighted Cauchy–Schwarz applied to \(\sum_{m>n}m^{-1+2\delta-2a}(1+\log m)^2\). This also justifies the equality to the true resolvent by finite-source approximation and component continuity. In the one-sided neighboring difference from row \(n\) to row \(n+1\), the switched boundary term cancels exactly: at \(m=n+1\) both branches contain the same product of the two exact columns at \(n+1\). Thus that difference uses the common split at its lower row \(n\). For the centered difference from \(n-1\) to \(n+1\), sum the two such adjacent differences, with splits at \(n-1\) and \(n\) respectively; we do not use a single split at \(n\) for both. (If a single center split is used, the other switched term gives a Wronskian correction bounded after multiplication by \(n\) by \(C|f_n|/\sqrt n=O(n^{-a-1/2})\), also polynomially small.) Replacing \(\sum_{m\le n}u_\sigma f\) by \(F(-\sigma^2)\), and retaining zero in place of the other tail, makes an error in the neighboring difference multiplied by \(n\) of only \(O(n^{2\delta-a}(1+\log n)^2)\), uniformly in \(\sigma\). This is polynomially small in the actual volume and integrable over the fixed low interval.

Apply the actual \(\Lambda_0\) to the low inverse integral. Its legitimacy follows from the norm integral for the inverse and the bounded \(\sqrt J\) multiplier on partial intervals, just as for the high part above. The sharper decaying-column derivative of the preceding packet gives the same exact Laplace asymptotic beyond the unrestricted source error:
\[
 \sqrt n(z_{\rm lo})_n=C(\log n)^{-2r-2}
 +O((\log n)^{-2r-3}),\qquad
 C=-8i b_r\Gamma(2r+2)/\pi\ne0.
\]
All \(n^{2\delta-a}\) and true Jost correction errors decay faster than any of the displayed log powers. In particular nothing here supposes the input is eventually zero. The calculation of the actual real spectral transform in the preceding odd-coefficient proof depends only on this coefficient tail: its cosine part has moments through \(\nu^{2r}\), and its sine part gives the nonzero harmonic-log coefficient after subtracting terms through \(\nu^{2r-2}\). Therefore
\[
 (Uz_{\rm lo})(\nu)=\sum_{j<r}p_j\nu^{2j}
 +\frac{(-1)^r C}{2(2r+1)!}\nu^{2r}\log(1/\nu)
 +O(\nu^{2r}),\qquad\nu\downarrow0.
\]
Absolute convergence away from zero and analytic normal convergence of the genuine Jost correction are exactly as before. Since \(Uz_{\rm hi}\) is analytic by §2, the complete actual \(z=z_{\rm lo}+z_{\rm hi}=\Lambda_0 Q^{-1/2}f\) has this same nonzero logarithmic singularity after subtracting its lower Taylor terms.

The output \(S f=Q^{-1/2}z\) genuinely exists by the bounded derivative and adjoint identity of the preceding packet. It cannot belong to \(D(V^b)\) for any \(b>0\), for that would imply \(Uz=\sqrt c\,\nu\,U(Sf)\) is analytic at zero, contradicting the displayed log. Thus
\[
 \boxed{\qquad 0\ne f\in D(V^a),\ a>0
 \quad\Longrightarrow\quad S f\notin\bigcup_{b>0}D(V^b).\qquad}
\]
This is a true global statement about the entire ordinary physical-volume observable on this \(\varepsilon=4\) lattice, not just a result restricted to finite spectral windows.

## 4. Consequence for the original literal coupled coefficient domain

Let \(A=V^{2/3} S V^{2/3}\) in its literal factor-by-factor Hilbert domain, with the actual inverse powers of \(Q\). If \(f\in D(V^{2/3+a})\), for some \(a>0\), then the input to \(S\) is in \(D(V^a)\), so the result above forces
\[
 D(A)\cap D(V^{2/3+a})=\{0\},\qquad a>0.
\]
The earlier explicit nonfinite domain construction remains consistent with this statement: only the minimum inner volume weight, with no further positive power, was ensured there.

Restore the actual scalar multiplier and \(m>0\). The local independent term in (61c) is exactly proportional to \(V^{4/3}(1-8\pi G\phi^2/3)\), with the coefficient \(1-8\pi G\phi^2/3\) vanishing at just two scalar values, a measure-zero set in the zero-mode \(L^2(\mathbb R,d\phi)\). Its literal multiplication domain implies the geometric vector \(f(\phi)\) belongs to \(D(V^{4/3})\) at almost every other scalar value, by Tonelli. The actual odd sandwich on each such fiber is proportional to \(A\) (and the prefactor \(\phi\) is nonzero except on another measure-zero set). If an original joint input belongs to both displayed operator domains, it follows at almost every scalar \(\phi\) that \(f(\phi)=0\). This reasoning also applies if one initially treats the outer volume and scalar multipliers jointly, since the scalar prefactor is nonzero almost everywhere. It is unaffected by adding perturbative Fock tensor components: project to each element of an orthonormal Fock basis on the genuine Hilbert tensor product, and all these projected fiber vectors must vanish in the separate coefficient domains.

Hence there is **no nonzero simultaneous Hilbert input domain for these separate literal ordered pieces**. The conclusion concerns the massive original gauge-invariant model: \(m=0\) eliminates both the explicit massive local term and the odd coefficient itself. It is not a statement about the distinct polarized Gowdy or other hybrid quantizations. It also does not rule out a densely defined *joint form* or simultaneous signed realization where the individual unbounded output terms are never required to be Hilbert vectors and genuine cancellations occur before their sum is closed. In particular it does not assert that the primary paper's perturbative physical equations or BO effective treatment are disproved. It proves that separate coefficient definitions plus the standard finite-geometry core do not establish an operator realization of the original exact-in-background, quadratic-in-perturbations constraint. A compatible **joint** domain, its closability/selfadjoint extensions and physical spectral inner product remain substantive requirements. The Lean leaf checks the exact weighted-conjugation row and Green-switch algebra, while the original unbounded weighted estimates and impossibility of the literal common domain are analytic.
