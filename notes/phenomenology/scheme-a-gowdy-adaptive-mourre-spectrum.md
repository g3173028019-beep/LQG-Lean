[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: occupation-adaptive conjugate operator gives true absence of singular continuous spectrum

Use exactly the original nonzero transverse \(s=|S|\) selfadjoint all-mode \(K_s\) of [arXiv:1005.5654](https://arxiv.org/html/1005.5654), its true volume and Fock graph estimates, and the exact current identity of [scheme-a-gowdy-band-virial-dynamics.md](scheme-a-gowdy-band-virial-dynamics.md). The latter had a positive exterior virial but its conjugate \(XJ_v\), \(X=1+\log(n+1)\), produced a positive form \(X Y^2\) not controlled on general finite spectral bands where true Fock occupations can grow like \(n^{1/3}\). It did not establish \(C^{1,1}\) regularity or exclude singular continuous spectrum. Here use an occupation-adaptive *relative* log-volume as a genuine conjugate operator, prove actual \(C^2\) resolvent regularity, and obtain a strict positive Mourre estimate modulo compact on every compact energy band. Therefore \(\sigma_{\rm sc}(K_s)=\varnothing\) for every fixed \(s\ne0\), on the complete original noncompact volume × all-mode Fock space. This is not asymptotic completeness of the previously constructed wave operators, and finite-multiplicity embedded point spectrum is not ruled out.

## 1. Original exact rows and the adaptive relative weight

The actual operator is
\[
 (K_s f)_n=a_n f_{n+1}+a_{n-1}f_{n-1}
 +(A_n H_0+B_n H_{\rm int}+c_s)f_n,\quad a_{-1}=0,
 \qquad x_n=n+1.
\]
Here \(a_n=a n+a_0+O(n^{-1}), a>0,\ A_n=\mathrm{const}(\varepsilon+2n)^{2/3},\ B_n=O(x_n^{-2/3})\), with the genuine differentiable asymptotic expansions evident from the source triad functions. On any compact nonzero \(s\) range the constants and inequalities are uniform; in particular
\[
\begin{split}
 &a_n\asymp x_n,\quad \Delta a_n=O(1),\quad \Delta^2 a_n=O(x_n^{-3}),\\
 &A_n\asymp x_n^{2/3},\quad \Delta A_n=O(x_n^{-1/3}),
    \quad \Delta^2 A_n=O(x_n^{-4/3}),\\
 &\Delta B_n=O(x_n^{-5/3}).
\end{split}
\]
These include finite exceptional sites by increasing constants; no asymptotic operator is substituted for \(K_s\). The exact earlier source estimates give
\[
 \|x^{-1/3}H_0 f\|\le C(\|K_s f\|+\|f\|),\qquad
 \|H_{\rm int}u\|\le C(\|H_0u\|+\|u\|).
\]
For \(P=1_I(K_s)\) on any fixed compact real energy band \(I\), the true \(E_nP,H_0E_nP,H_{\rm int}E_nP\) are compact. Therefore finite-shift errors with ordinary scalar coefficients tending to zero, or with coefficients multiplying \(H_0\) or \(H_{\rm int}\) that are \(o(x^{-1/3})\), are compact after \(P\); this follows by the true weighted graph estimate on the tail and fixed-volume compactness on the finite part.

Let \(L\) be the original unilateral shift, \(Y=L+L^*,\ J_0=i(L-L^*)\). Put
\[
 M_n=(A_n/x_n)H_0,\quad X=1+\log x,\quad
 J_v=i[K_s,X]=i(b_nL-(b_nL)^*),\quad b_n=a_n(X_{n+1}-X_n).
\]
The earlier exact log-current theorem gives \(b_n=a+O(x^{-1})\), \(\Delta b_n=O(x^{-2})\), \(\Delta^2 b_n=O(x^{-3})\) and \(J_v\) bounded and preserving \(D(K_s)\). Dividing the genuine source row by \(x\) gives on \(D(K_s)\)
\[
 M+aY=R_b,\quad
 R_b=x^{-1}(K_s-c_s)+O(x^{-1})\text{ neighboring shifts}-x^{-1} B_n H_{\rm int}.
\]
In particular \(M\) is \(K_s\)-graph bounded and \(X R_b\) is graph bounded and compact after \(P\). The exact second current is
\[
 C_v=i[K_s,J_v]=a^2Y^2+(a/3)(MY+YM)+R_0 ,
\]
where \(R_0\) has ordinary \(O(x^{-1})\) finite-shift coefficients and \(O(x^{-4/3})H_0\), \(O(x^{-5/3})H_{\rm int}\) coefficients; \(X R_0P\) is compact. This is the already audited original current row, not an independently assumed symbol. Similarly \(X[M,Y]P\) is compact.

Now, crucially, put the **adaptive multiplier**
\[
 t_n(E)=\frac{x_n}{(1+E)^3},\qquad
 w_n(E)=\log(1+t_n(E)),\qquad g_n(E)=\frac{t_n(E)}{1+t_n(E)},\qquad E=H_0 .
\]
It is diagonal in actual volume and complete Fock occupation, with \(0\le w\le X\) and \(g\le w\). Derivatives in \(x\) of \(w_n(E)\) of every fixed positive order are \(O(x^{-k})\) uniformly in \(E\ge0\), and \(g\) has the analogous derivative bound. The adaptive weight measures true \(x/(1+H_0)^3\), the sharp scale from the earlier actual Fock-energy estimate. Since \(M\asymp E x^{-1/3}\le C t^{-1/3}\), the scalar functions \(w^j M\) for every integer \(j\ge1\) are globally bounded. This follows from \((\log(1+t))^j t^{-1/3}\) bounded on \((0,\infty)\), including both endpoints; also \(w M^2\) is bounded. In particular
\[
 wY=(wR_b-wM)/a
\]
is graph bounded despite \(w\) itself being unbounded, by the true row identity. The graph statements extend from the common finite core by closure; for example, \(wYf\) is the actual multiplication applied to \(Yf\) because the multiplication is closed. On bands \(wR_bP\) is compact by the stronger prior \(X R_bP\) estimate.

## 2. True selfadjoint adaptive conjugate and regularity of its original commutators

Define on the actual finite volume/finite occupation core
\[
 \mathcal A=(wJ_v+J_v w)/2.
\]
In each actual occupation channel it is an imaginary nearest-neighbor Jacobi matrix with upper coefficient \(i d_n(E)\),
\[
 d_n(E)=b_n\,[w_n(E)+w_{n+1}(E)]/2.
\]
The coefficients are positive and \(\le C(1+\log x_n)\). Each channel is essentially selfadjoint by the ordinary Jacobi Carleman criterion \(\sum_n d_n^{-1}=\infty\) (equivalently gauge its imaginary links to positive real links, without changing the domain conclusion). The direct sum has the stated actual finite-volume finite-occupation core by its graph density, giving the unique selfadjoint closure \(\mathcal A\). This proof does not require any invariant product domain of \(H_0\) and \(H_{\rm int}\).

We prove \(K_s\in C^2(\mathcal A)\) in the usual strong-resolvent commutator sense. First verify the two commutators on this core with uniform \(K_s\)-graph bounds. All actions of \(K_s\) and of the intermediate commutators on finite tests do belong to \(D(\mathcal A)\) when required: they have finite volume support, where the coefficients \(d_n(E)\) are bounded in the entire Fock space (the interaction may generate infinitely many occupations). Thus the products in this calculation use the actual graph factors.

### Free and interaction first commutators

Write \(K_{\rm free}\) for the genuine diagonal-\(H_0\) part, and \(V=\operatorname{diag}(B_n H_{\rm int})\). Terms of \(i[V,\mathcal A]\) are just original finite shifts with one actual \(H_{\rm int}\) and one diagonal \(d_n\) on either side. Since \(0\le w(E)\le X\) and it commutes with \(H_0\), the norm of each term is bounded by the norm of a finite-shift action with coefficients \(C X x^{-2/3}\) times the \(H_0+1\) graph norm. The same remains true if a multiplier is after rather than before \(H_{\rm int}\), by its uniform bound over the whole Fock fibre. Such commutators are graph bounded and compact after \(P\), by the actual \(x^{-1/3}H_0\) estimate. There is no \(H_0H_{\rm int}\) product in any error.

For the first commutator itself set \(J_w=i[K_s,w]\) on the true core. Its free hopping component has upper row \(i a_n(w_{n+1}-w_n)\); the free onsite commutes with \(w\). The derivative relation \(x\partial_x w=g\) implies
\[
 J_w=(gJ_v+J_v g)/2+R_w .
\]
The geometric coefficients of \(R_w\) are \(O(x^{-1})\): the ratio \((w_{n+1}-w_n)/(X_{n+1}-X_n)\) is a weighted average of \(g(x)\) with measure \(dx/x\), differing from the average of its two endpoint values by at most \(C/x_n\) uniformly in the Fock energy. Here \(b_n\) is bounded. The other component of \(R_w\) is the true \(i[V,w]\), graph bounded and compact after \(P\) by the same \(X x^{-2/3}\) estimate. Similarly \([J_v,g]\) and \([Y,w]\) have ordinary coefficients \(O(x^{-1})\) and are compact after \(P\).

On the common core,
\[
 C=i[K_s,\mathcal A]=\tfrac12(J_wJ_v+J_vJ_w)
                       +\tfrac12(w C_v+C_v w).
\]
The first term is graph bounded by \(J_v\)'s original graph invariance and the bound on \(J_w\). For the second term, note \(wY^2=YwY+[w,Y]Y\) and
\[
 wMY=(wM)Y,\qquad wYM=Y(wM)+[w,Y]M.
\]
The right sides are graph bounded by the true bounds on \(M,wY,wM\). Also \(wR_0\) is graph bounded by the earlier weighted coefficients. Thus \(wC_v\) is graph bounded. The difference \(C_vw-w C_v\) is again graph bounded: its free geometric row commutators have coefficients \(O(x^{-1})\) times the bounded geometric current coefficients; its \(H_0\) part has coefficients \(O(x^{-1})M\), with commuting Fock multipliers; and the interaction terms are bounded with at most \(X\) multiplying the earlier decaying \(H_{\rm int}\) coefficients. This proves \(C\) is an actual operator bounded from \(D(K_s)\) with its graph norm into the ordinary Hilbert space.

### Second commutator

The true coefficients of \(i[K_{\rm free},\mathcal A]\) are, respectively,
\[
 2(a_n d_n-a_{n-1}d_{n-1}),\quad
 a_{n+1}d_n-a_n d_{n+1},\quad
 d_n(A_{n+1}-A_n)H_0
\]
on the diagonal, upper second and upper first shifts, with adjoint lower rows. The scalar \(c_s\) disappears. These are the same original two-shift commutator identities used earlier, now with adaptive \(d_n\). Because \(b_n\) has the stated genuine difference estimates and \(w\) its uniform derivative bounds, \(d_n=O(1+w_n)\), \(\Delta d_n=O(x^{-1}+w_n x^{-2})\), \(\Delta^2d_n=O(x^{-2}+w_nx^{-3})\), uniformly in \(E\) (neighboring \(w\) values differ by \(O(x^{-1})\)). The diagonal and second-shift coefficients in this first commutator are \(O(1+w_n)\); their first differences are \(O((1+w_n)/x_n)\), by expanding the first two true products, with the displayed derivative estimates on \(a_n,d_n\). The first-shift \(H_0\) coefficient has magnitude \(O(w_n M_n)\), with adjacent difference \(O((1+w_n)M_n/x_n)\), using \(\Delta A_n,\Delta^2A_n\). These quantities are all diagonal functions of the *same* \(H_0\).

In any second commutator with \(\mathcal A\), the free coefficient products therefore cancel their zeroth-shift parts exactly: for two coefficients \(u,d\), the shifted difference is \(u(d_{\rm shifted}-d)+d(u-u_{\rm shifted})\), with a fixed finite number of neighboring shifts. For the geometric coefficients the resulting bound is \(O((1+w)^2/x)\), globally bounded since \(w\le X\). For the first-shift \(H_0\) coefficient it is bounded by \(C[(1+w)wM/x+(wM)(1/x+w/x^2)]\), also globally bounded by the uniform adaptive \(w^kM\) bounds. At the finitely many actual boundary sites the same bound is finite directly, since \(w_n(E)E\) is uniformly bounded for each fixed \(n\). All lower row products have the same estimates. Thus the **free** second commutator is bounded in the full Hilbert norm. The interaction second commutator consists of the genuine finite-shift terms with one \(B_n H_{\rm int}\) and two \(\mathcal A\) coefficients on either side (some shift, none change Fock occupation except \(H_{\rm int}\)). As before they are bounded by the shifted weights \(C X^2 x^{-2/3}(H_0+1)\) in graph norm, irrespective of noncommutation of \(w\) with Hint. Therefore
\[
 C_2=i[C,\mathcal A]
\]
is genuinely \(K_s\)-graph bounded on the exact finite tests and extends as such. These estimates do not involve differentiating a continuum approximation to a Fock symbol. In particular the second Fock commutator has only one Hint, never an \(H_0H_{\rm int}\) product.

### Graph invariance and strong-resolvent regularity

For completeness, the computed graph estimates do imply the needed abstract regularity for this unbounded conjugate. The group \(e^{it\mathcal A}\) preserves each Fock occupation subspace exactly since the volume coefficients are diagonal in \(H_0\). It preserves all polynomial volume-weight spaces: for the bounded caps \(W_R=\min(x^p,R)\) with \(p\ge0\), the actual relative shift commutator \([\mathcal A,W_R]W_R^{-1}\) is uniformly bounded, since its relative neighboring weight difference is \(O(1/x)\) and the hopping coefficient at most \(C X\). For fixed \(R\) it is an ordinary bounded commutator, so differentiate the capped norm on \(\mathcal A\) domain, use Gronwall, then Fatou to remove the cap. This gives locally uniform operator bounds on each weighted norm. Strong continuity in that norm follows first for a finite packet by combining the bound for one higher moment with ordinary strong continuity on each finite volume, then by density and the weighted uniform bounds. The same argument using the integrated group derivative shows differentiation in any such weighted norm for a finite packet (its \(\mathcal A\) image has all these moments).

For finite Fock occupation support, the original \(K_s\) action on a vector with a given extra volume moment is bounded in the corresponding lower volume weight, by its actual linear hopping and \(H_0,H_{\rm int}\) graph estimates; its finite Fock support **input** is all that is needed, not finite occupation support of its output. The same holds for \(C,C_2\) on such weighted inputs by their finite-shift formulas with at most one Hint and polynomial/logarithmic volume coefficients. Hence for a finite core packet \(f\), \(e^{it\mathcal A}f\) stays in the genuine \(K_s\) domain with all volume moments and finite occupation support, and \(K_s e^{it\mathcal A}f\), \(C e^{it\mathcal A}f\) lie in \(D(\mathcal A)\) by the uniform logarithmic row bound (although their Fock support may be infinite). Weighted differentiation and finite-volume approximation thus justify the actual strong identities
\[
 \frac{d}{dt}\big(e^{-it\mathcal A}K_s e^{it\mathcal A}f\big)
   =e^{-it\mathcal A}C e^{it\mathcal A}f,\qquad
 \frac{d}{dt}\big(e^{-it\mathcal A}C e^{it\mathcal A}f\big)
   =e^{-it\mathcal A}C_2 e^{it\mathcal A}f .
\]
The derivatives are Hilbert-continuous on compact time intervals on these genuine packets. From the graph bound on \(C\) the first identity gives by Gronwall
\(\|K_s e^{it\mathcal A}f\|\le C_L(\|K_s f\|+\|f\|)\) for \(|t|\le L\). The original core is a \(K_s\) graph core. Passing by its approximation and closedness gives invariance of \(D(K_s)\) under the whole group (both time signs), locally uniform graph bounds, and strong continuity in that graph norm. Both displayed integrated derivative identities then extend by graph-norm approximation to every \(f\in D(K_s)\), with strong continuity of their right sides following from the same graph continuity and the two graph bounds.

Thus the true \(K(t)=e^{-it\mathcal A}K_s e^{it\mathcal A}\) has a common invariant graph domain, and its first and second strong derivatives as maps from that graph to the ordinary Hilbert space are the displayed conjugates. The genuine nonreal resolvents \(R(t)=(K(t)-z)^{-1}\) are locally bounded as maps into this common graph, and strongly continuous there. Use the exact resolvent identity \(R(t+h)-R(t)=-R(t+h)(K(t+h)-K(t))R(t)\); it gives the strong graph derivative \(-R(t)K'(t)R(t)\), and another differentiation, using the preceding strong derivative of \(K'(t)\) on that graph, gives the true second strong resolvent derivative. The bounds are locally uniform. This verifies precisely \(K_s\in C^2(\mathcal A)\). A finite-mode approximation is not used for this regularity; every interaction commutator was paid in its actual all-mode Hilbert graph.

## 3. Strict positive adaptive Mourre estimate modulo true compact errors

On the genuine common core, take the quadratic pairing of the first commutator. By the exact identity for \(J_w\), its first part has leading positive \(\langle J_v\psi,g J_v\psi\rangle\): the difference from \(gJ_v\) is a bounded coefficient current commutator plus \(R_w\), which is compact after the true band projection as proved above. The second part has leading
\[
 (a^2/3)\langle Y\psi,w Y\psi\rangle.
\]
Explicitly, in \(wC_v\) move one \(Y\) through \(w\) at cost \([Y,w]\), compact after the band. In the mixed \(MY+YM\) term use \(wM=Mw\) and move \(Y\) through \(w\) at the same cost, now paired with \(M P\) which is bounded. The principal mixed real part is \(2\Re\langle Y\psi,w M\psi\rangle\). Substitute the true \(M\psi=-aY\psi+R_b\psi\), whose \(wR_bP\) is compact. Therefore the leading coefficient is exactly \(a^2-2a^2/3=a^2/3\). The \(wR_0P\) pairing is compact. Since \(wY\) and these other graph actions are already controlled, the identities extend in the ordinary \(K_s\) graph before restricting to the band. There is no assumption that a general \(P\psi\) has finite \(w\)-norm by itself. We have proved the true band identity
\[
 P\,i[K_s,\mathcal A]\,P
   =P J_v g J_v P+(a^2/3)P Y w Y P+\text{compact on }P\mathscr H .
\]

To bound the right side below strictly, let \(B_\delta=1_{\{t<\delta\}}\), the actual joint volume/free-Fock multiplier projector. For \(\delta\le1/8\), on \(t<\delta\) the free \(E=H_0\) satisfies \(1+E>(x/\delta)^{1/3}\ge2\), hence \(M=A_n E/x\ge c\delta^{-1/3}\). The genuine bound on \(MP\) therefore gives \(\|B_\delta P\|\le C\delta^{1/3}\). Applying either nearest shift changes \(x\) by one and not \(E\), so its ratio \(t\) by at most a factor two. Hence \(\|B_\delta YP\|+\|B_\delta J_vP\|\le C\delta^{1/3}\). On the complement of \(B_\delta\) both \(g\) and \(w\) are at least \(g_\delta=\delta/(1+\delta)>0\). Thus the two leading terms above are bounded below on band vectors by
\[
 g_\delta(\|J_v\psi\|^2+(a^2/3)\|Y\psi\|^2)
           -C g_\delta\delta^{2/3}\|\psi\|^2 .
\]
By the actual current compactness \(J_v-aJ_0\) after \(P\) and the exact unilateral-shift identity
\[
 J_0^2+Y^2=2(LL^*+L^*L)=4I-2 E_0^*E_0
\]
whose first-site term is compact after the band, the right side is at least
\[
 \big(4a^2/3-C\delta^{2/3}\big)g_\delta\|\psi\|^2
       +\langle\psi,K_c\psi\rangle
\]
for a true compact selfadjoint \(K_c\) on the spectral band. Choose sufficiently small fixed \(\delta>0\) to make the first constant strictly positive. This proves the genuine Mourre estimate on every compact energy interval:
\[
 \boxed{\quad P\,i[K_s,\mathcal A]\,P\ \ge c_{I,s}P+K_{I,s},
       \qquad c_{I,s}>0,\ K_{I,s}\ {\rm compact}.\quad}
\]
The occupation-adaptive \(w\) is essential for the graph regularity in §2; the positivity proof makes no assumption that high-Fock states can be truncated away, or that fixed-occupation scattering channels exhaust the spectrum.

## 4. Actual spectral conclusion and limitations

Apply the standard selfadjoint Mourre theorem with \(C^2(\mathcal A)\) regularity and compact remainder (E. Mourre, [*Absence of singular continuous spectrum for certain self-adjoint operators*, Commun. Math. Phys. 78, 391–408 (1981)](https://doi.org/10.1007/BF01942331); a modern explicit \(C^2\) statement is Theorem A.5 in [Duerinckx–Shirley, Appendix A](https://mitia.duerinckx.web.ulb.be/publications-DS22.pdf)). Its hypotheses here are the **actual** selfadjoint source \(K_s\) and actual selfadjoint \(\mathcal A\), the genuine \(C^2\) resolvent regularity from §2, and the strict positive estimate modulo compact on every compact interval from §3. Accordingly the original all-mode source has no singular continuous spectrum at any finite real energy, for each fixed \(s\ne0\). Together with the previously independently proved actual locally finite point spectrum,
\[
 \boxed{\quad \sigma_{\rm sc}(K_s)=\varnothing,\qquad
 K_s\text{ has only its AC part and locally finite finite-multiplicity eigenvalues.}\quad}
\]

The same argument works for the actual original UV cutoff operators retaining free spectators (their actual graph bounds, onsite and current estimates are uniform on compact nonzero \(s\) intervals). The ordinary limiting absorption principle on strict-Mourre subintervals **away from the actual eigenvalues** also follows for this genuine adaptive conjugate. No embedded eigenvalue is asserted absent; absence of singular continuous fibre spectrum is not equality of the joint ordinary physical measure to Lebesgue if moving point branches persist, and does not prove scattering completeness. It narrows the matrix-measure reality-norm comparison's possible singular part to genuine moving point components. In particular ordinary zero threshold of \(K_s\) at parameters admitting zero eigenstates and its uniform variation in \(s\) still require separate analysis; one may not infer simultaneous large-\(s\) ordinary window limits merely from this fixed-fibre Mourre theorem.

The Lean companion verifies the exact shifted-coefficient difference cancellation and the actual \(1/3\) virial coefficient and lower-bound arithmetic. The genuine unbounded commutator regularity, band compactness and application of the standard spectral theorem are analytic proofs.
