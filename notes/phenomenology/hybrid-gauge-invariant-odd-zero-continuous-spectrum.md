[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive hybrid odd MS volume sandwich: dense range, trivial zero kernel, and true singular Weyl sequences on the entire real line

For the exact odd background coefficient of [arXiv:1503.03907v2, Eq. (61a)](https://arxiv.org/html/1503.03907v2#S6), let \(A=V^a S V^a,\ a=2/3,\ S=Q^{-1/2}\Lambda_0 Q^{-1/2}\), on the true positive \(\varepsilon=4\) geometric semilattice. Its literal domain was proved dense in the preceding [actual odd dense-domain result](hybrid-gauge-invariant-odd-dense-domain.md), even though no nonzero vectors have an additional positive volume moment. We now establish **dense range** of the same ordered symmetric operator and construct explicit singular Weyl sequences of its true finite-output nonfinite-input domain at every real spectral value. In particular zero is in the continuous spectrum of its symmetric closure; every compatible selfadjoint extension, if one exists, has the entire real axis as essential spectrum and no zero eigenvector. This does not establish existence or uniqueness of such an extension and is not a statement about zero of the complete signed MS constraint.

## 1. Actual odd compatibility functional is unbounded in the output volume norm

Keep \(Q=cJ_0,\ V_n=V_*n,\ \chi_n=\sqrt n f_n,\ \chi_0=0,\ w_n=n+1/2\), and
\[
 (J_0 f)_n=\sqrt n[w_n(\chi_n-\chi_{n+1})+w_{n-1}(\chi_n-\chi_{n-1})],\qquad
 (\Lambda_0 f)_n=i\sqrt c\sqrt n(\chi_{n+1}-\chi_{n-1}).
\]
For finite \(w\), the previous construction uses \(z=Q^{1/2}w,\ d_n=z_n/(i\sqrt c\sqrt n)\) and \(\ell(w)=\sum_{n\ {\rm odd}}d_n\). If \(\ell(w)=0\), the genuine two parity tails give \(h\in D(Q^{1/2})\), \(\Lambda_0h=Q^{1/2}w\), and the exact literal input/output
\[
 f_w=V^{-a}Q^{1/2}h\in D(A),\qquad A f_w=V^a w.
\]
We already proved \(\ell\) continuous in the true \(Q\) graph. To control the range, however, its behavior in only the output norm \(\|V^a w\|\) matters.

Write \(v_{\rm all,n}=1/\sqrt n,\ v_{\rm odd,n}=\mathbf1_{n\ {\rm odd}}/\sqrt n,\ v_{\rm even}=v_{\rm all}-v_{\rm odd}\), as generalized columns, not Hilbert vectors. The original \(J_0 v_{\rm all}=(1/2)e_1\) in the finite-component sense. For its true positive resolvent \(\mathcal R_\sigma=(J_0+\sigma^2)^{-1}\), the generalized nonnegative sum \((\mathcal R_\sigma v_{\rm all})_n\) is finite and bounded by \(\sigma^{-2}v_{\rm all,n}\). This can be proved through the genuine finite Dirichlet comparison as follows. Compress \(J_0\) to sites \(1,\dots,N\) with its original diagonal and offdiagonal, retaining the positive energy. Its inverse at \(-\sigma^2\) is entrywise nonnegative by the positive heat-semigroup argument already proved. On this finite box \(J_{0,N} v_{\rm all}|_{1:N}\ge0\), since the omitted negative right link gives an extra positive boundary term. Hence \(\sigma^2\mathcal R_{\sigma,N} v_{\rm all}|_{1:N}\le v_{\rm all}|_{1:N}\). The compressed resolvents increase entrywise as the box increases: comparing a fixed smaller box to the larger homogeneous row gives a nonnegative source at its right boundary. Their limit is the true full resolvent by the original common core/ESA theorem. Monotone convergence of these nonnegative sums thus gives the stated bound. It is not use of a finite-box spectrum as the actual operator.

For odd \(n\), consider the pairing defining \(\ell(e_n)\), with \(e_n\) the true site vector. From the genuine square-root resolvent formula and \(Q=cJ_0\),
\[
 i\ell(e_n)=\langle v_{\rm odd},J_0^{1/2}e_n\rangle
 =\frac2\pi\int_0^\infty \left[v_{\rm all,n}
 -\sigma^2(\mathcal R_\sigma v_{\rm odd})_n\right]\,d\sigma.
\]
This equality is legitimate even though \(v_{\rm odd}\notin\ell^2\). First pair \(J_0^{1/2}e_n\) with the finite truncation of \(v_{\rm odd}\), keeping the **full** resolvent in the integral. Its Bochner norm convergence is known (the finite source lies in \(D(J_0)\)). For truncations containing \(n\), the integral's scalar integrand is nonnegative, using the full generalized positive comparison above. It decreases pointwise as the truncation includes more odd sites, and is dominated by the integrable nonnegative integrand of the first fixed truncation. Dominated convergence gives the integral limit; the genuine \(\sqrt{m}(J_0^{1/2}e_n)_m=O((\log m)^{-3})\) tail from the preceding odd proof gives absolute convergence of the paired component sums as well. The pairing is therefore exactly the already-defined \(\ell(e_n)\).

The integrand is at least \(\sigma^2(\mathcal R_\sigma v_{\rm even})_n\), again by the true comparison with \(v_{\rm all}\). For odd \(n\) and \(\sigma\in[n,2n]\), retain the one actual neighboring even site \(n+1\). The true full positive resolvent dominates that of the two-site Dirichlet box \(n,n+1\) (their equation comparison has only positive boundary sources). Its exact offdiagonal inverse element is
\[
 \frac{(n+1/2)\sqrt{n(n+1)}}
 {(2n^2+\sigma^2)(2(n+1)^2+\sigma^2)
  -[(n+1/2)\sqrt{n(n+1)}]^2}\ge \frac{c_0}{n^2}.
\]
The denominator is strictly positive by the original positive compression, and is bounded above by \(C n^4\) on that interval, while the numerator is bounded below by \(c n^2\). Consequently
\[
 v_{\rm all,n}-\sigma^2(\mathcal R_\sigma v_{\rm odd})_n
 \ge c_1 n^{-1/2}\quad(\sigma\in[n,2n],\ n\ {\rm odd}).
\]
Integrating this actual positive contribution of length \(n\) gives the sought noncancellation lower bound
\[
 |\ell(e_n)|\ge c_2\sqrt n,\qquad n\ {\rm odd}.
\]

It follows at the physical \(a=2/3\) that the functional \(L(y)=\ell(V^{-a}y)\) on finite output vectors is Hilbert-unbounded: on the odd unit basis its coefficients have squared sum at least \(\sum_{n\ {\rm odd}} c n^{1-2a}=\infty\). Its kernel is norm dense, by explicit finite correction. For any fixed finite \(y\) with \(L(y)\ne0\), use a disjoint far finite set of odd sites on which \(\sum_{n}|L(e_n)|^2\to\infty\), and subtract there the vector with coefficients \(L(y)\overline{L(e_n)}/\sum_n|L(e_n)|^2\). It makes the exact functional vanish while its norm tends to zero. The entire resulting finite kernel is contained in the actual range of \(A\): for such a finite \(y\), take \(w=V^{-a}y\), apply the previous literal-domain construction, and \(A f_w=y\).

Thus \(\overline{\operatorname{Ran}A}=\ell^2\). In particular \(\ker A^*=\{0\}\), and the nonzero reference direction \(w_*\) with \(\ell(w_*)\ne0\) used below can be any one of these odd site vectors. This density result does not imply any gap or bounded inverse.

## 2. High-volume alternating local states and genuine polynomial graph estimates

We construct a singular sequence using finite *outputs*, but the corresponding actual inputs \(f_w\) are genuinely nonfinite; no finite-cutoff operator spectrum is used. Let \(N\) be a large integer, \(L=\lfloor\sqrt N\rfloor\), and choose one fixed nonzero real \(C^\infty\) compactly supported profile \(F\) on \((-1,1)\). Normalize the true finite geometry vector
\[
 (h_N)_n=b_N(-1)^n L^{-1/2} F((n-N)/L),\qquad \|h_N\|=1 .
\]
Here \(b_N\) stays bounded above and below by positive constants by ordinary Riemann sums. Define \(z_N^0=\Lambda_0 h_N\); it is finite and has true high alternating form \((-1)^n L^{-1/2}(N/L)\) times a compact smooth profile with uniform fixed-order derivatives in \(x=(n-N)/L\). This follows from the actual row
\[
 i\sqrt c\sqrt n[\sqrt{n+1}(h_N)_{n+1}-\sqrt{n-1}(h_N)_{n-1}],
\]
since the alternating signs at the two neighboring sites are equal and opposite to the central sign. The smooth difference costs one \(L^{-1}\), and the weight coefficient change costs \(N^{-1}\); the common \(\sqrt n\sqrt{n\pm1}\) magnitude is \(O(N)\). In particular \(\|z_N^0\|\le C N^{1/2}\).

Set \(B_N=J_0/(4N^2)-I\). Applying \(B_N\) to any finite high alternating packet with such smooth scaled profile costs \(O(N^{-1/2})\) in each fixed scaled \(C^m\) norm, at expense of one derivative. To verify this using the exact tridiagonal row, gauge by \((-1)^n\); the offdiagonal coefficients become positive. On the fixed scaled \(x\) support (also allowing any fixed number of neighboring shifts), each of the normalized diagonal and two link coefficients, before the subtraction of \(I\), differs from \(1/2,1/4,1/4\) respectively by \(O(L/N)\) in fixed scaled \(C^m\) norms. Their sum minus 1 has the same bound. Separate out that sum term and write the other pieces as the actual two neighboring profile differences \(G(x\pm1/L)-G(x)\), bounded in \(C^m\) by \(L^{-1}\|G\|_{C^{m+1}}\). Thus the claimed cost is \(O(L/N+1/L)=O(N^{-1/2})\); any fixed number of applications shifts the support only by that many actual lattice sites. Induction on that fixed number gives
\[
 \|B_N^j h_N\|\le C_j N^{-j/2},\qquad
 \|B_N^j z_N^0\|\le C_j N^{1/2-j/2}
\]
for each fixed \(j\). All these vectors belong to the genuine common finite \(J_0\) core. This is a high-lattice alternating local calculation, not a continuum derivative approximation to the operator.

Let \(P_4(x)\) be the fourth-degree Taylor polynomial for \(x^{-1/2}\) at 1. The true nonnegative spectral variable \(x\) on \([0,\infty)\) satisfies the global remainder bound
\[
 (1+\sqrt x)\,|\sqrt x P_4(x)-1|\le C|x-1|^5 .
\]
For instance at \(t=\sqrt x\ge0\) the exact numerator identity is
\[
128(t P_4(t^2)-1)=(t-1)^5(35t^4+175t^3+345t^2+325t+128),
\]
and \(x-1=(t-1)(t+1)\), proving the bound uniformly including the far side \(x=0\). Define the true finite vector
\[
 w_N^{\rm raw}=\frac{1}{2\sqrt c N}P_4(J_0/(4N^2))z_N^0.
\]
By the actual previous graph-packet bounds, \(\|w_N^{\rm raw}\|\le C N^{-1/2}\), and its support is contained in \([N-L-5,N+L+5]\). By the exact spectral calculus and the global remainder identity,
\[
 \|\sqrt Q w_N^{\rm raw}-z_N^0\|+
 \|\sqrt Q(\sqrt Q w_N^{\rm raw}-z_N^0)\|
 \le C(1+N)\|B_N^5 z_N^0\|=O(N^{-1}).
\]
This controls the whole actual unbounded \(Q\) graph error of the intermediate true source, not the spectrum of the polynomial's finite support.

To impose the exact compatibility, take \(w_N^0=Q^{-1/2}z_N^0\in D(Q)\), which need not be finite. Its norm is bounded by 2 since \(w_N^0=R^*h_N\) with the actual bounded \(R=\overline{\Lambda_0Q^{-1/2}}\). Its compatibility is exactly 0 by the finite \(h_N\) Λ telescope. By the constant-plus-alternating compatibility estimate of the preceding dense-domain proof, the constant part of \(\ell(w_N^{\rm raw}-w_N^0)\) is bounded by \(C\|w_N^{\rm raw}-w_N^0\|\le C\), and the alternating part by \(C(\|z-z_N^0\|+\|\sqrt Q(z-z_N^0)\|)=O(N^{-1})\), with \(z=\sqrt Q w_N^{\rm raw}\). Hence \(\ell(w_N^{\rm raw})=O(1)\). Fix a single finite \(w_*\) with \(\ell(w_*)\ne0\), available from §1, and set
\[
 \widetilde w_N=w_N^{\rm raw}
       -\ell(w_N^{\rm raw})w_*/\ell(w_*).
\]
These true finite vectors are exactly compatibility-neutral. Their correction in the \(Q\) graph has norm \(O(1)\), independent of \(N\). As \(V^a\asymp N^a\) on the raw support, the actual output bound is
\[
 \|V^a\widetilde w_N\|\le C(1+N^{a-1/2})=O(N^{1/6}).
\]

## 3. Actual literal-domain input norm, weak escape, and zero spectrum

By the genuine parity-tail construction applied to \(\widetilde w_N\), obtain \(\widetilde h_N\in D(Q^{1/2})\) and
\[
 f_N=V^{-a}Q^{1/2}\widetilde h_N\in D(A),\qquad Af_N=V^a\widetilde w_N.
\]
The true derivative source of \(\widetilde h_N\) is \(\sqrt Q\widetilde w_N\). Its difference from \(z_N^0\) is \(O(1)\) in the true \(Q^{1/2}\) graph by the spectral error and fixed correction above. The exact parity-Hardy estimate of the preceding dense-domain packet therefore gives \(\|Q^{1/2}(\widetilde h_N-h_N)\|=O(1)\), with no carrier identification other than the actual row. Consequently
\[
 \|f_N-V^{-a}Q^{1/2}h_N\|=O(1).
\]

To see the necessary weak escape in the actual physical volume, rather than assuming it from the location of the finite output, approximate \(\sqrt Q h_N\) in its **Hilbert** norm using the cubic Taylor polynomial \(P_3^+(x)\) of \(\sqrt x\) at 1:
\[
 g_N=2\sqrt c N\,P_3^+(J_0/(4N^2))h_N .
\]
The global bound \(|\sqrt x-P_3^+(x)|\le C|x-1|^4\) follows for example from the exact identity
\[
16(t-P_3^+(t^2))=-(t-1)^4(t^2+4t+5),\quad t=\sqrt x\ge0 .
\]
Therefore \(\|\sqrt Q h_N-g_N\|\le C N\|B_N^4 h_N\|=O(N^{-1})\) by the full actual spectral calculus. Moreover \(g_N\) is supported at the original sites \(N+O(L)\), and its norm is \(2\sqrt c N(1+O(N^{-1/2}))\), since \(P_3^+(1+B_N)h_N=h_N+O(N^{-1/2})\) in norm. Hence
\[
 \|V^{-a}g_N\|\ge c N^{1-a}=c N^{1/3}.
\]
This yields \(f_N=V^{-a}g_N+O_{\ell^2}(1)\) with \(\|f_N\|\ge c N^{1/3}-C\). The normalized \(u_N=f_N/\|f_N\|\) belongs to the **literal true ordered domain**, has norm one, and converges weakly to zero, since its comparison component has actual site support tending to infinity and its normalized error tends to zero. Its full original output obeys
\[
 \|A u_N\|\le C N^{1/6}/(c N^{1/3}-C)\longrightarrow0 .
\]

The previously established dense domain and symmetry give a closed symmetric \(\overline A\); the dense range proved in §1 gives \(\ker A^*=\{0\}\), hence \(\ker\overline A=\{0\}\) and \(\overline{\operatorname{Ran}\overline A}=\ell^2\). The normalized actual sequence above rules out a bounded inverse at zero, and surjectivity would give a bounded inverse by closedness, so zero lies in the continuous spectrum of \(\overline A\). If a compatible selfadjoint extension exists, it is contained in \(A^*\), so zero is not its eigenvalue, and the same genuine weak-zero Weyl sequence puts zero in its essential spectrum. This does not select an extension. The sequence uses no spectral approximation of a finite-cutoff matrix as a physical spectrum: the finite polynomials are test preparation on the actual original \(J_0\), the inverse parity-domain construction is exact, and the final residual is the actual full \(A\).

## 4. Extension to every real spectral value with actual ordered inputs

The same true local mechanism admits a genuinely continuous spectral parameter. Fix \(\lambda\in\mathbb R\), and in the \(h_N\) preparation above replace the alternating phase by
\[
 p_N=\pi+\delta_N,\qquad
 \delta_N=\frac{2\sqrt c}{V_*^{2a}}\lambda N^{1-2a}
 =\frac{2\sqrt c}{V_*^{4/3}}\lambda N^{-1/3}.
\]
Thus \(h_{N,n}=b_N e^{ip_N n}L^{-1/2}F((n-N)/L)\), with the same normalization and \(L=\lfloor\sqrt N\rfloor\). The phase must be factored out exactly before differentiating scaled profiles. In the scaled residual \(B_N\) the two links now carry the exact phases \(e^{\pm i\delta_N}\) after the alternating sign. Their row sum differs from the same value at zero \(\delta_N\) by \(O(\delta_N^2+|\delta_N|\,|b_+-b_-|)\), since their leading phases combine to \(2\cos\delta_N\) and the two link coefficients differ by \(O(N^{-1})\), uniformly with each fixed scaled derivative. Hence
\[
 \|B_N G\|_{C^m}\le C_{\lambda,m}(L/N+L^{-1}+\delta_N^2+|\delta_N|/N)
              \|G\|_{C^{m+1}}=O(N^{-1/2})\|G\|_{C^{m+1}}
\]
on the factored profiles. The true local support remains within that many sites after each power. This is the same exact row estimate, now with complex oscillation retained, not a formal momentum symbol substituted for the source.

In the genuine \(\Lambda_0\) row the leading phase contribution is \(-2\sqrt c\,n\sin p_N\,h_{N,n}=2\sqrt c\,n\sin\delta_N\,h_{N,n}\). The true neighbor profile variations and weight variations give the \(\ell^2\) estimate
\[
 \|z_N^0-2\sqrt c\,N\delta_N h_N\|
 \le C_\lambda(N/L+L|\delta_N|+N|\delta_N|^3+1)=O(N^{1/2}).
\]
Indeed the first difference of the compact smooth envelope costs \(L^{-1}\), the weight deviation of \(n\) from \(N\) is \(O(L)\), and the exact sine Taylor remainder is \(O(|\delta_N|^3)\). Factoring the same phase, \(z_N^0\) is \(N^{2/3}L^{-1/2}\) times a uniformly smooth compact profile, with at most \(O(N^{1/2})\) smaller components. Thus the fixed-power bounds are now \(\|B_N^j h_N\|\le C_{\lambda,j}N^{-j/2}\) and \(\|B_N^j z_N^0\|\le C_{\lambda,j}N^{2/3-j/2}\).

Use exactly the same global polynomial and genuine compatibility correction from §2. Their estimates now give, before correction,
\[
 \|w_N^{\rm raw}\|=O(N^{-1/3}),\qquad
 \|\sqrt Q w_N^{\rm raw}-z_N^0\|
    +\|\sqrt Q(\sqrt Q w_N^{\rm raw}-z_N^0)\|=O(N^{-5/6}).
\]
The correction remains a bounded multiple of the same fixed \(w_*\), since \(w_N^0=Q^{-1/2}\Lambda_0 h_N=R^*h_N\) is uniformly bounded and its compatibility vanishes. Parity-Hardy stability again gives \(\|f_N-V^{-a}Q^{1/2}h_N\|=O(1)\). Applying the same true cubic square-root polynomial and using the fact that the \(O(N^{1/2})\) first Taylor difference has support \(N+O(L)\), hence costs \(N^{-a}\) under \(V^{-a}\), yields
\[
 \|f_N-2\sqrt c N V^{-a}h_N\|=O(1).
\]
For the actual output, the fourth-degree inverse-root polynomial differs from its constant term by \(O(\|B_N z_N^0\|)=O(N^{1/6})\) before division by \(2\sqrt c N\). The genuine \(\Lambda_0\) phase estimate above then gives
\[
 \|Af_N-\delta_N V^a h_N\|=O(N^{1/6}).
\]
Here \(V^a\) multiplies only true finite high-volume support in the raw polynomial vector and \(h_N\); the fixed compatibility correction costs \(O(1)\) in the output.

On the actual support of \(h_N\), \(V_n^{2a}=V_*^{2a}N^{2a}(1+O(L/N))\). The chosen value of \(\delta_N\) makes the leading two true factors match at \(n=N\), and hence
\[
 \|\delta_N V^a h_N-\lambda\,2\sqrt c N V^{-a}h_N\|
 \le C_\lambda N^{1-a}(L/N)=O(N^{-1/6}).
\]
Combining the estimates gives \(\|(A-\lambda)f_N\|=O(N^{1/6})\), whereas \(\|f_N\|\ge cN^{1/3}-C\). The normalized \(f_N\) are weak-zero, since the leading approximant \(2\sqrt c N V^{-a}h_N\) has true support tending to infinity and the norm error is bounded. This proves for every fixed real \(\lambda\) a genuine singular Weyl sequence in the actual literal domain of \(A\).

Consequently the real approximate point spectrum of the symmetric closure contains the whole real line. If a compatible selfadjoint extension exists, its spectrum is exactly \(\mathbb R\) and its essential spectrum is also \(\mathbb R\), by these actual weak-zero sequences and selfadjointness. The dense range proof above additionally excludes its zero eigenvector, but does not exclude embedded eigenvalues at other real \(\lambda\). Still no existence, uniqueness, absolute-continuity or group-averaging inference for the full signed constraint is made.

The Lean companion verifies the two global polynomial spectral remainder factorizations. The actual resolvent comparison, unstable alternating packet estimates, exact compatibility correction and Weyl/closure argument are analytic. This concerns only the genuine odd coefficient of the published gauge-invariant model, not a proof of physical zero density/inner product for the complete interacting constraint.
