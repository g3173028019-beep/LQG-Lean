[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive hybrid LQC: the genuine two-variable homogeneous scalar–volume constraint has infinite equal deficiency indices

The original massive gauge-invariant hybrid background of [arXiv:1503.03907v2, Eqs. (58)–(59)](https://arxiv.org/html/1503.03907v2#S6) has the actual signed homogeneous operator \(H_b=\kappa Q-\mu V^2\phi^2\). Its instantaneous scalar-clock slices were already proved limit-circle in the subcritical nonzero potential range. That did not decide the **full** operator with the actual scalar kinetic derivative acting, and an instantaneous boundary condition need not define a selfadjoint two-variable constraint. Here prove directly that the original massive full homogeneous signed constraint \(\pi_\phi^2-H_b\) on the true scalar–volume Hilbert space is **not essentially selfadjoint and has deficiency indices \((\infty,\infty)\)**, even on either fixed scalar parity sector. This is a genuine two-variable result; no frozen scalar value, Born–Oppenheimer replacement, finite geometry, or finite scalar oscillator cutoff is taken. It does not determine the deficiency of the complete inhomogeneous perturbative constraint, whose original joint operator domain has independent inverse/UV obstructions.

## 1. The exact two-variable original row

Use exactly the actual positive \(\varepsilon=4\) semilattice \(v=4n\), \(n\ge1\), \(V_n=V_*n\) with the true source constants as in [the geometric inverse theorem](hybrid-gauge-invariant-massive-inverse-omega-threshold.md):
\[
 Q=cJ_0,\qquad
 (J_0 f)_n=2n^2 f_n-a_n f_{n+1}-a_{n-1}f_{n-1},
 \quad a_n=(n+\tfrac12)\sqrt{n(n+1)},\quad a_0=0.
\]
Here \(c>0\), \(\kappa=9/(16\pi^2G^2\gamma^2)>0\), \(\mu=3m^2/(4\pi G)>0\) for the actual inflaton mass \(m>0\). In units of the source's canonical scalar representation, \(\pi_\phi^2=-\partial_\phi^2\). Set \(k=\kappa c>0,\omega=\sqrt\mu V_*>0\). Twice the homogeneous constraint differs only by the source overall factor, and its exact signed row is
\[
 (C\Psi)_n=k[a_n\Psi_{n+1}+a_{n-1}\Psi_{n-1}-2n^2\Psi_n]
             +\left[-\partial_\phi^2+\omega^2 n^2\phi^2\right]\Psi_n.
\]
This acts symmetrically on \(\mathscr D_0=c_{00}(\mathbb N_{>0})\otimes_{\rm alg}\mathcal S(\mathbb R)\), dense in the true \(\ell^2(\mathbb N_{>0};L^2(\mathbb R,d\phi))\). Its real coefficients and actual scalar derivative make ordinary complex conjugation a commuting antiunitary involution. Both scalar parity signs reduce this domain and row. The aim is the adjoint of this actual common original operator; the scalar derivative is retained exactly below.

Let \(h_j\) be the normalized real Hermite eigenfunctions of \(-\partial_y^2+y^2\), eigenvalue \(2j+1\), and define genuine site-dependent scalar profiles
\[
 u_j(x,\phi)=(\omega x)^{1/4}h_j(\sqrt{\omega x}\,\phi),
 \qquad x>0,\quad j=0,1,\ldots .
\]
At each \(n\) they are actual orthonormal \(L^2(d\phi)\) vectors, and satisfy the exact local scalar derivative equation
\[
 (-\partial_\phi^2+\omega^2n^2\phi^2)u_j(n)=(2j+1)\omega n u_j(n).
\]
Their change with the *actual varying geometry* matters. On these Schwartz functions let \(\mathscr D=\phi\partial_\phi+1/2\). Then
\[
 \partial_x u_j(x)=\frac{1}{2x}\mathscr D u_j(x),\qquad
 \mathscr D u_j(x)=\tfrac12\sqrt{j(j-1)}\,u_{j-2}(x)
                 -\tfrac12\sqrt{(j+1)(j+2)}\,u_{j+2}(x).
\]
Omit the nonexistent negative-index term. This follows directly by differentiating the normalized dilation and using the harmonic oscillator ladder identities \(\mathscr D=(a^2-a^{\dagger 2})/2\). Thus for each fixed finite \(j\), \(\|\partial_x^r u_j(x)\|\le C_{r,j}x^{-r}\), since repeated derivatives are finite combinations of powers of this generator on a fixed Hermite function. In particular neighboring-site Taylor estimates hold in the actual scalar Hilbert norm, not only pointwise.

## 2. Actual volume oscillations and the first scalar mixing correction

Fix any \(j\ge0\), and choose
\[
 \beta_j=\sqrt{(2j+1)\omega/k}>0,\qquad
 f_j(x)=x^{-3/4}\exp(2i\beta_j\sqrt x).
\]
This is the leading volume WKB family selected by actual positive quantum scalar oscillator energy \((2j+1)\omega n\); it is not the oscillatory tail of a fixed numerical value of \(\phi\). The power \(x^{-3/4}\) rather than \(x^{-1}\) is forced by this different joint scaling.

First verify directly in the exact scalar Jacobi row the cancellation of its large real and imaginary terms. For \(p\in\mathbb R\) let \(F(x)=x^p e^{2i\beta_j\sqrt x}\). Its derivative identities are
\[
 \frac{F'}F=\frac p x+i\beta_jx^{-1/2},
 \qquad
 \frac{F''}F=-\beta_j^2/x
     +i\beta_j(2p-\tfrac12)x^{-3/2}+p(p-1)/x^2 .
\]
For each fixed derivative order \(r\), \(|F^{(r)}(x)|\le C_r x^{p-r/2}\) for large \(x\), by the product rule (the phase derivatives have the required decreasing powers). The exact original coefficients satisfy \(a_n=n^2+n+O(1)\), \(a_{n-1}=n^2-n+O(1)\). Taylor the symmetric and antisymmetric scalar differences at \(n\), through order two with the fourth- and third-derivative remainders respectively. This yields
\[
\begin{split}
 a_n F(n+1)+a_{n-1}F(n-1)-2n^2F(n)
 &=n^2F''(n)+2nF'(n)+O(n^p)\\
 &=[-\beta_j^2n+i\beta_j(2p+\tfrac32)\sqrt n]F(n)+O(n^p).
\end{split}
\]
The errors are genuinely \(O(n^p)\): the two derivative remainders cost at most \(n^2O(n^{p-2})+n O(n^{p-3/2})\), while the exact bounded coefficient differences cost \(O(n^p)\). The \(O(1)\) algebraic derivative term \(p(p+1)F\) is included in this bound. Also
\[
 a_n F(n+1)-a_{n-1}F(n-1)
   = 2i\beta_j n^{3/2}F(n)+O(n^{p+1})
\]
by the same Taylor estimates. For \(p=-3/4\) the \(\sqrt n\) imaginary term cancels **exactly**, and \(k\beta_j^2=(2j+1)\omega\) cancels the leading real \(-n\) row against the actual scalar oscillator eigenvalue. This would give a square-summable residual if the scalar oscillator basis did not vary with \(n\).

Instead, for the actual product \(f_j(n)u_j(n)\), expand \(u_j(n\pm1)=u_j(n)\pm u'_j(n)+O_j(n^{-2})\) in Hilbert norm. The extra hopping contribution is
\[
 \begin{split}
 &k[a_n f_j(n+1)(u_j(n+1)-u_j(n))+
     a_{n-1}f_j(n-1)(u_j(n-1)-u_j(n))]\\
 &\hspace{1em}= i k\beta_j n^{1/2} f_j(n)\mathscr D u_j(n)+O_{L^2_\phi}(n^{-3/4}).
 \end{split}
\]
Indeed the leading antisymmetric coefficient just computed multiplies \(u_j'=(2n)^{-1}\mathscr D u_j\), and the errors are \(O(n^{p+1}n^{-1})+O(n^{p+2}n^{-2})=O(n^p)\). The leading term \(n^{1/2}f_j(n)\sim n^{-1/4}\) is **not** square summable, so ignoring the scalar mixing would not give an adjoint vector.

Cancel exactly this genuine mixing by adjacent Hermite modes. Put
\[
 d_{lj}=\langle u_l(x),\mathscr D u_j(x)\rangle ,
 \quad l\in\{j-2,j+2\}\cap\mathbb N_0,\qquad
 c_{jl}=-\frac{i k\beta_j d_{lj}}{2(l-j)\omega}.
\]
The \(d_{lj}\) are independent of \(x\) and given by the actual ladder formula in §1. Define
\[
 \Psi^{(j)}_n=f_j(n)\left[
     u_j(n)+n^{-1/2}\sum_{l=j\pm2,\ l\ge0}c_{jl}u_l(n)\right].
\]
One may alter finitely many initial sites arbitrarily, for example set the first site to zero to avoid using any \(x=0\) formula. This changes only finitely many actual row components and no tail statement.

For any correction term \(c_{jl}F(n)u_l(n)\) with \(F=n^{-1/2}f_j\), the preceding scalar Taylor identities now have \(p=-5/4\). The real leading term relative to the local \(l\)-oscillator energy is exactly
\[
 [(2l+1)\omega-k\beta_j^2]n\, c_{jl}F(n)u_l(n)
 =2(l-j)\omega\, c_{jl}\sqrt n\, f_j(n)u_l(n).
\]
Its scalar imaginary \(\sqrt n F\) term is now \(O(f_j)\); the basis change of \(u_l(n)\) also costs at most \(O(\sqrt n |F|)=O(n^{-3/4})\) by the preceding derivative bound with \(p=-5/4\). All other errors are smaller. Summing these finitely many actual neighboring Hermite corrections cancels exactly \(i k\beta_j\sqrt n\, f_j\mathscr D u_j\) by the definition of \(c_{jl}\). Hence the **complete** actual two-variable row has
\[
 \boxed{\quad
 \|(C_{\rm row}\Psi^{(j)})_n\|_{L^2_\phi}\le C_j n^{-3/4}
 \quad\text{for large }n,\qquad
 \|\Psi^{(j)}_n\|\le C'_j n^{-3/4}.\quad}
\]
Here \(C_{\rm row}\) denotes the displayed genuine full formal row, not a truncation. Both sums of squared bounds converge. Each component is a genuine scalar Schwartz function. Therefore \(\Psi^{(j)}\in D(C^*)\) with \(C^*\Psi^{(j)}=C_{\rm row}\Psi^{(j)}\): pair against each finite-volume Schwartz test, integrate the actual scalar derivative by parts, and use exact adjacent shift symmetry; the putative row is a bona fide entire Hilbert vector and hence the resulting functional is bounded in the original Hilbert norm. This proves adjoint membership, not just a formal asymptotic mode.

## 3. Actual boundary form identifies infinite independent deficiency directions

Use the Hilbert product linear in the second argument. For the true adjoint vectors define their Hermitian boundary form
\[
 [\Psi^{(j)},\Psi^{(l)}]=
 \frac{\langle\Psi^{(j)},C^*\Psi^{(l)}\rangle
       -\langle C^*\Psi^{(j)},\Psi^{(l)}\rangle}{2i}.
\]
The two infinite Hilbert pairings are absolutely convergent by Cauchy–Schwarz from the bounds just proved. On a finite partial volume sum through \(n=N\), the real scalar oscillator differential part cancels componentwise by integration by parts and internal neighboring hoppings cancel exactly; the original left boundary is \(a_0=0\). Therefore
\[
 [\Psi^{(j)},\Psi^{(l)}]
  =\lim_{N\to\infty}\frac{k a_N}{2i}
    [\langle\Psi^{(j)}_N,\Psi^{(l)}_{N+1}\rangle
       -\langle\Psi^{(j)}_{N+1},\Psi^{(l)}_N\rangle].
\]
This is the exact original volume boundary current including the actual varying scalar Hilbert profiles.

For the diagonal, put
\(v_j(n)=u_j(n)+n^{-1/2}\sum c_{jl}u_l(n)\).
Then \(\|v_j(n)\|^2=1+O(n^{-1})\) by orthogonality and \(\|v_j(n+1)-v_j(n)\|=O(n^{-1})\) by the proven derivatives and neighboring coefficients. Hence \(\langle v_j(n),v_j(n+1)\rangle=1+O(n^{-1})\). The exact scalar coefficient obeys
\[
 \overline{f_j(n)}f_j(n+1)
  = n^{-3/2}(1+O(n^{-1}))
       \exp[i\beta_j n^{-1/2}+O(n^{-3/2})i].
\]
Its imaginary part is \(\beta_j n^{-2}+O(n^{-3})\); multiplying by the \(1+O(n^{-1})\) complex scalar overlap changes it by at most \(O(n^{-5/2})\). Since \(a_N/N^2\to1\), the boundary form satisfies
\[
 [\Psi^{(j)},\Psi^{(j)}]=k\beta_j>0 .
\]
In particular its adjoint is not symmetric, proving actual non-ESA of the **full** homogeneous signed constraint.

For two distinct fixed \(j,l\), the normalized scalar basis is orthogonal at each same \(n\); hence \(\langle v_j(n),v_l(n)\rangle=O(n^{-1/2})\), while replacing either \(n\) by \(n+1\) changes the overlap by \(O(n^{-1})\). Write this common same-site overlap as \(\alpha_n\). The difference of the two volume coefficient products
\[
 \overline{f_j(n)}f_l(n+1)-\overline{f_j(n+1)} f_l(n)
\]
is \(O(n^{-2})\), since both individual products are \(O(n^{-3/2})\) and their neighboring relative phase/amplitude variations are \(O(n^{-1/2})\). Multiplication by \(\alpha_n\) therefore costs \(O(n^{-5/2})\); the two shifted-overlap errors have the same bound. The boundary coefficient \(ka_n=O(n^2)\) makes the whole cross boundary term \(O(n^{-1/2})\to0\). This proves the exact resulting diagonal boundary form
\[
 \boxed{\quad [\Psi^{(j)},\Psi^{(l)}]=\delta_{jl}\,k\beta_j .\quad}
\]

The original dense symmetric \(C\) is closable. For a closed symmetric operator its adjoint graph decomposes by the von Neumann deficiency spaces at \(+i\) and \(-i\); the imaginary quadratic boundary form vanishes on the closed symmetric domain and equals \(\|u_+\|^2-\|u_-\|^2\) on those two defect components. Any \(m\)-dimensional strictly positive subspace of this form maps injectively into the positive deficiency component. The \(m\) actual adjoint vectors \(\Psi^{(j)}\) just constructed give such a subspace for arbitrary \(m\), by the proven exact diagonal positive form. Hence the positive deficiency index is infinite; separability bounds it by countable infinity. Ordinary complex conjugation commutes with the real actual operator and maps the two deficiency subspaces antiunitarily, so the negative index equals the positive one. Consequently
\[
 \boxed{\quad n_+(C)=n_-(C)=\infty.\quad}
\]
The entire proof applies separately to even \(j\)'s and to odd \(j\)'s, because both the original scalar parity and the \(j\mapsto j\pm2\) corrections preserve it. Thus both actual parity sectors separately have infinite equal deficiency indices; imposing scalar even parity alone does not restore essential selfadjointness.

This implies existence of infinitely many selfadjoint homogeneous realizations in the actual Hilbert space, including parity-preserving and ordinary real-conjugation-preserving choices (select a unitary identification of the equal defect subspaces on each parity, with conjugation-respecting bases). It does **not** select one as physical, nor infer its full spectrum, group-averaged physical inner product, or the behavior of the complete inhomogeneous perturbative constraint after adding the actual singular inverse terms. The exact weak-row and literal-domain problems of that inhomogeneous constraint remain. The new point is that retaining the true scalar derivative, rather than freezing the scalar as a clock, still does not ensure uniqueness of the homogeneous signed operator at infinite volume. The proof includes genuine scalar derivative–geometry mixing, whose leading correction is essential for the actual adjoint-domain property. The companion Lean file verifies the WKB amplitude cancellation and the actual oscillator-eigenvalue-gap mixing cancellation algebra; the Hilbert-norm Taylor bounds, boundary limit and deficiency-space theorem are analytic.

## 4. Actual independent boundary phases and incompatibility with a domain contained in the positive comparison forms

The constructed outgoing adjoint vectors have incoming partners \(\Psi^{(j),-}=\overline{\Psi^{(j)}}\) by the true real source symmetry; write \(\Psi^{(j),+}=\Psi^{(j)}\). Their negative boundary diagonal is \(-k\beta_j\). The outgoing/incoming mixed boundary form vanishes: for distinct \(j,l\) the identical different-Hermite overlap bounds used above apply (conjugating the scalar phase does not change its neighbor variation), while for the same \(j\) the pairing \([\Psi,\bar\Psi]=0\) follows exactly from the real action \(C^*\bar\Psi=\overline{C^*\Psi}\) and the two symmetric products in its definition. Thus for any fixed finite collection of actual scalar excitation labels the neutral combinations
\[
 \Psi^{(j),+}+e^{i\vartheta_j}\Psi^{(j),-},
 \qquad \vartheta_j\in\mathbb R/(2\pi\mathbb Z),
\]
have identically zero boundary form on their span, for arbitrary chosen phases. They have nonzero defect classes because their positive/outgoing pairings are nonzero. By the von Neumann graph decomposition this finite neutral subspace prescribes an isometry between its equal-dimensional subspaces of the two infinite deficiency spaces, extendible to a unitary on the entire deficiency spaces by completing orthonormal bases. This gives a selfadjoint homogeneous extension incorporating each independently chosen finite collection of **actual volume-infinity reflection phases**. Scalar parity can be preserved by selecting the phases and extending separately in each parity. The neutral subspace is also invariant under true complex conjugation, since each displayed combination conjugates to itself times \(e^{-i\vartheta_j}\); completing the remaining defect bases compatibly with that antiunitary gives real extensions as well. This describes finite collections without presuming the constructed outgoing channels already form a complete boundary basis. It shows concrete physical boundary freedom, not just the cardinality of abstract extensions.

More strongly, **no selfadjoint extension of this actual homogeneous constraint can have its entire operator domain contained in the natural separate positive-form graph**
\[
 \mathcal D_{\rm sep}=D(Q^{1/2})\cap D(\pi_\phi)\cap D(V\phi).
\]
This is the homogeneous part of the positive comparison graph used for the actual MS weak form. To prove the claim take any \(u\in D(C^*)\cap\mathcal D_{\rm sep}\). For each fixed original \(n\), its scalar oscillator distributional row belongs to \(L^2_\phi\): the adjoint equation on single-site Schwartz tests gives that row as \((C^*u)_n\) minus the finite genuine neighboring volume contributions. The scalar oscillator is itself ESA on Schwartz, so this identifies the true component in its ordinary adjoint/operator domain and justifies the same boundary Green identity used above with \(u\) against any \(\Psi^{(j)}\). All full pairings converge since both are genuine adjoint-domain vectors.

Set \(\chi_n=\sqrt n u_n\) and \(\eta_n=\sqrt n\Psi^{(j)}_n\). The exact scalar positive oscillator lower estimate, applied sitewise, is
\[
 \omega n \|u_n\|^2\le
 \|\pi_\phi u_n\|^2+\omega^2 n^2\|\phi u_n\|^2.
\]
The separate kinetic and \(V\phi\) form assumptions imply \(\sum_n\|\chi_n\|^2=\sum_n n\|u_n\|^2<\infty\). The true positive \(Q\) form identity, with actual reduced coordinate \(\chi_n\) and endpoint zero, gives
\(\sum_n (n+\tfrac12)\|\chi_{n+1}-\chi_n\|^2<\infty\).
These inequalities follow on the stated closed forms by their finite/form cores, or on arbitrary Hilbert-valued scalar spectator by the actual tensor graph. The established outgoing packet estimates give
\(\|\eta_n\|=O(n^{-1/4})\) and
\(\|\eta_{n+1}-\eta_n\|=O(n^{-3/4})\):
the leading phase changes by \(O(n^{-1/2})\) and the scalar Hermite basis by \(O(n^{-1})\).

The exact cross boundary term, using \(a_n/\sqrt{n(n+1)}=n+1/2\), is proportional to
\[
 (n+\tfrac12)\left[
  \langle\chi_n,\eta_{n+1}-\eta_n\rangle
  -\langle\chi_{n+1}-\chi_n,\eta_n\rangle\right].
\]
Its absolute value is bounded by
\[
 C(n^{1/4}\|\chi_n\|+
       n^{3/4}\|\chi_{n+1}-\chi_n\|).
\]
This bound tends to zero along a common subsequence: the nonnegative sequence
\(\|\chi_n\|^2+n\|\chi_{n+1}-\chi_n\|^2\) is summable, so its product by \(n^{1/2}\) has liminf zero, since \(\sum n^{-1/2}\) diverges. The genuine cross boundary form is an existing full limit by the adjoint Hilbert pairings. Its subsequence limit is therefore its actual value, zero. It follows that
\(
[u,\Psi^{(j)}]=0
\)
for every such \(u\).

If a selfadjoint extension \(C_{\rm ext}\) of the original \(C\) had \(D(C_{\rm ext})\subset\mathcal D_{\rm sep}\), these exact cross identities for every member of that domain would imply \(\Psi^{(j)}\in D(C_{\rm ext}^*)=D(C_{\rm ext})\) with its true adjoint action. But \(\Psi^{(j)}\) has strictly positive boundary diagonal, impossible in a symmetric domain. Equivalently it does not belong to \(\mathcal D_{\rm sep}\), since \(\sum n\|\Psi^{(j)}_n\|^2\) diverges by its asymptotic norm \(n^{-3/4}(1+O(n^{-1}))\). This proves the boxed physical-domain obstruction:
\[
 \boxed{\quad
  C_{\rm ext}\text{ selfadjoint extension of the original full
  homogeneous }C\ \Longrightarrow\
  D(C_{\rm ext})\not\subset\mathcal D_{\rm sep}.
 \quad}
\]
It strengthens the original weak-graph caveat: even before including inhomogeneous inverse/UV terms, the positive separate-form comparison graph cannot contain the whole operator domain of a selfadjoint realization of the signed homogeneous constraint. This does not prohibit a different indefinite closed-form theory or a physical operator with genuine cancellations on an enlarged domain, and it does not extend the no-go to the full inhomogeneous operator without further analysis.
