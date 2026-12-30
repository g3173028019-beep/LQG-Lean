[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original normalized MS background: polynomial common-graph approximants to the actual mass output

The dense real actual common mass/homogeneous domain of the normalized massive gauge-invariant MS background gives Hilbert outputs \(af\) and \(G_{\rm norm}f\), but does not make \(af\) an ordinary mass-domain vector. We give a quantitative replacement: a dense family of actual damped-and-transported background domains with a stronger Hilbert control norm, and linear maps \(B_N\) of each such domain into itself satisfying
\[
 \|B_N f-af\|\le C N^{-d}\|f\|_{\mathscr Y},\qquad
 \|B_N f\|_{\mathscr Y}\le C N^c\|f\|_{\mathscr Y}
\]
for some fixed \(c,d>0\) on each family. This is an approximation to the true mass output by genuine joint-domain vectors, **not** invariance of the homogeneous graph under exact mass functional calculus. It is useful for a recursive approximation of the ultraviolet oscillator dressing with controlled graph costs; it does not by itself prove any all-mode Hilbert sum.

## 1. Actual control spaces and uniform estimates independent of forcing support

Fix a sufficiently large left endpoint \(x_0>1\) in the physical scalar coordinate \(x=|\phi|^4/4\), a fixed translation \(c\ge0\) with \(x_0>c+\delta\), \(\delta>0\), and either scalar sign half-line. Use the genuine high-scalar damped equation on \(X\ge x_0\) (here \(X\) is the old coordinate):
\[
 Q_d u_X=G(X)u+K^*\widetilde g,\quad
 Q_d=i\mathcal B-\alpha K^*K,\quad
 G(X)=c_4 I-(4X)^{-1/2}\mathcal C_2-(4X)^{-1}\mathcal C_0>c_1 I,
\]
with fixed \(\alpha>0\) and zero left data. The external physical source \(\widetilde g\) is genuine finite geometry at every scalar, smooth compactly supported inside \((x_0,\infty)\). Impose the actual threshold neutrality on its scalar slices
\[
 \ell_Y(\widetilde g)=\sum_n d_n\widetilde g_n=0,\qquad
 d_n=\frac{h_n^{(0)}Y_n}{\sqrt n},\quad
 h_n^{(0)}=\sum_{j=1}^n(2j-1)^{-1}.
\]
This is not a restriction of the physical mass operator; it is a convenient dense family of external controls. Indeed a given finite-volume control can be neutralized by one remote component \(-\ell_Y/d_M\), with \(d_M\asymp M^{5/6}\log M\). Its auxiliary source \(K^*\) times this correction tends to zero also in the actual \(Q^{1/2}\) graph:
\(\|Q^{1/2}K^* e_M/d_M\|=\|QY^{-1} e_M/d_M\|=O(M^{-1/6}/\log M)\) and the zeroth graph bound is smaller. The same argument applies to every finite scalar derivative of a compact control. The finite \(K^*\) input range is dense by the genuine compact geometry result. Thus restricting to neutral controls does not change the physical density argument of the damped construction with prescribed compact targets.

Define the physical state \(f\) from this source by solving the genuine damped equation, \(f_{\rm old}=Ku\), and applying the previously proved exact scalar transport \(X=x+c\) to both the solution and its true mass weak output. This is a linear injection from the external source into physical states: if the physical \(f\) is zero, injectivity of \(K\) implies \(u=0\), and the actual equation and injectivity of \(K^*\) force \(\widetilde g=0\). Give the resulting real linear domain the Hilbert control norm
\[
 \|f\|_{\mathscr Y}^2
   =\sum_{j=0}^{8}\int_{x_0}^\infty
             (1+X)^{16}\|V^8\partial_X^j\widetilde g(X)\|^2dX.
\]
Its completion below is denoted by the same symbol; the constants may depend on this fixed scalar translation/interval and \(\alpha\), not on the scalar support or finite geometry support of the control. Both signs give such domains; their union is physically dense by the actual global transport and source-density proof. We only require these deliberately strong finite-order control norms to get **some** polynomial bounds, not optimal exponents.

Here are the support-independent estimates needed for this norm. Normalize a nonzero control to have \(\|f\|_{\mathscr Y}=1\). Hilbert-valued scalar Sobolev on unit windows with comparable weights shows that the weighted external derivatives through order seven satisfy
\(\|V^8\widetilde g^{(j)}(X)\|\le C (1+X)^{-8}\).
The same bound without the volume multiplier holds for \(h^{(j)}=K^*\widetilde g^{(j)}\). In the actual auxiliary damped equation and its derivative equations of the preceding proof, the augmented energies for \(u^{(j)}\), \(j\le6\), have the exact negative damping term and current derivative coefficient \(G'\), \(O(X^{-3/2})\); lower derivative coefficients \(G^{(\ell)}=O(X^{-\ell-1/2})\). Each additional forcing derivative is controlled by the displayed integrable bounds, *independent of its compact support length*. Successive Gronwall yields uniform ordinary auxiliary derivative bounds (normalize the source norm as above; bound cross terms with the external forcing by its integrable norm times one plus the energy, not a nonintegrable constant times the energy). This argument can be made on the original finite spectral proof projections and passed to the genuine infinite geometry as before.

The earlier actual smooth-cutoff interpolation holds with \(\theta=7/10\), so \(p=\theta/(1-\theta)=7/3>2\). The derivative energy decay comparison also works when the forcing does not yet vanish, with the support-independent tail bounds just proved. Write the augmented energy \(E_j\) of the \(j\)-th differentiated equation, \(k_j=h^{(j)}+\sum_{\ell=1}^j\binom j\ell G^{(\ell)}u^{(j-\ell)}\). Its negative dissipation bounds \(E_j^{1/\theta}\) from the interpolation and the uniform next derivative bound, up to \(C\|k_j\|^{2/\theta}\). The lower \(G\) derivative terms are handled successively. For cross terms with \(h^{(j+1)}\), use the exact Young estimate
\(C \sqrt{E_j}\|h^{(j+1)}\|\le C X^{-3/2} E_j+C X^{3/2}\|h^{(j+1)}\|^2\).
The latter term is \(O(X^{-29/2})\). This and the lower derivative terms (after their estimates) decay faster than \(X^{-p-1}\). Thus comparison with \(C_j X^{-p}\) proves the same \(O(X^{-p})\) squared decay uniformly, at least through \(j=5\), even if the scalar support is arbitrarily long. Integrating the genuine \(u,v=u_X\) energy identities with their \(X\), respectively \(X^2\), weights gives \(\int X\|K u_X\|^2\) and \(\int X^2\|K u_{XX}\|^2\) bounded uniformly in the norm. The additional external terms are integrable because their squared norm decays at least \(X^{-16}\), while the already obtained energies decay \(X^{-p}\), \(p>2\). This is the actual global physical damping estimate including scalar second derivatives.

Use the exact direct \(K\)-equation of the homogeneous graph proof, with \(F_j=K u^{(j)}\), \(\mathcal A_X=H D_X V^{1/3}\):
\[
 (c_4I-\mathcal A_X)F_j
 =iK\mathcal B u^{(j+1)}-\alpha KK^*F_{j+1}-K h^{(j)}
       +\sum_{\ell=1}^j\binom j\ell\mathcal A_X^{(\ell)}F_{j-\ell}.
\]
The actual left finite-shift row is small in all the fixed weighted graphs in use. The already proved actual \(V^{4/3}K\mathcal B\) bound and \(KK^*=Y^{-1}QY^{-1}\) \(2/3\) weight gain apply; \(K h^{(j)}=KK^*\widetilde g^{(j)}\) has its high volume weights and the above uniform decay. First invert in \(D(V^{2/3})\) successively in \(j\), then in \(D(V^{4/3})\) using the now established \(2/3\) moment of \(F_{j+1}\). For \(j=0,1,2\) (and as many additional derivatives as needed within the stated finite order) this proves the actual weighted physical norms bounded with squared \(O(X^{-p})\) tails, uniformly in the input control support. There is no use of unknown weighted invariance of the auxiliary spectral projections: these are estimates on the original exact full geometry equation.

It follows that the original physical outputs \(f\), \(a f\), and \(G_{\rm norm}f\) have Hilbert norms bounded by \(C\|f\|_{\mathscr Y}\): the last uses the normalized \(O(V^{4/3})\) true geometric row, the \(\phi^2 V^{4/3}\) moment, and the preceding true weighted second derivative integral. The actual normalized mass comparison graph factors are controlled as previously, also uniformly. Translation by the fixed \(c\) preserves these conclusions with constants depending on \(c,\delta\), by its genuine range formula and local norm weights. Thus the abstract Hilbert completion of the control norm embeds continuously into the physical common operator graph for any chosen true mass/homogeneous selfadjoint extensions agreeing on the constructed common domain (these extensions are closed). It is physically dense in the corresponding translated-support Hilbert subspace. All statements here extend by homogeneity to arbitrary control norm.

For the approximation we need only the following weaker quantitative regularity of the **actual mass output** on that translated-support subspace. Pull it back to the old coordinate \(X=x+c\), and write the pulled-back Hilbert function as \(g(X)\). The true transport formula expresses it as bounded smooth scalar combinations of \(4X(\alpha F_1+\widetilde g)\) and \(g_j=V^{1/3}D_jV^{1/3}f_{\rm old}\), \(j=0,2\), for the actual local finite-shift rows \(D_j\). The above moment and derivative estimates give
\[
 \boxed{\quad
 \|V^{2/3} g\|_{L^2(dX/X)}
 +\|\partial_X g\|_{L^2(dX/X)}
 +\|X^{1/12}g\|_{L^2(dX/X)}
 \le C\|f\|_{\mathscr Y}.
 \quad}
\]
For example the damped term \(X F_1\) with its \(2/3\) moment and its derivative \(F_1+X F_2\) have squared tails integrable as \(\int X^{1-p}dX\); the additional \(X^{1/12}\) factor costs \(1/6\) in this exponent and is still integrable at \(p=7/3\). The local \(g_j\) rows cost only \(V^{2/3}\), so their \(2/3\)-moment requires the already proved \(V^{4/3}\) moment of \(f\); their derivatives and the transport coefficient derivatives have the same or better integrability. This supplies the needed uniform positive scalar and volume regularity of the *actual transported mass output*, without any assumption about its own mass operator domain.

## 2. Replace the desired output by a finite actual threshold-neutral target

For an integer parameter \(N\) large compared with the fixed left coordinate, first cut \(g(X)\) at spatial spin-volume index \(n\le N\) (ordinary volume lattice cutoff) and scalar \(X\lesssim N\) with a fixed smooth rescaled compact cutoff. Smooth in scalar \(X\) by a causal \(C_c^\infty\) averaging kernel of width \(1/N\), supported in nonnegative shifts in the argument \(g(X-s)\). Extend by zero to the left when making this convolution; the actual solution and output initially vanish, and causal convolution preserves the allowed left support. In the physical \(dX/X\) norm the three errors are at most \(C N^{-2/3}\), \(C N^{-1/12}\), and \(C N^{-1}\), times the input \(\mathscr Y\) norm, respectively: the first two use the just proved moments, and the last uses the actual first derivative estimate and the bounded ratio of \(X\) to \(X-s\) for \(X\ge x_0>1,\ |s|\le1/N\). The derivative of the scalar cutoff is \(O(1/N)\) and causes no larger error. Call the resulting physical finite-geometry compact smooth profile \(g_N^{(0)}\). All its fixed-order scalar Sobolev and polynomial volume norms grow at most polynomially in \(N\) times the input norm: convolution derivatives cost powers of \(N\), support \(X\le 2N+1\) converts \(dX/X\) to ordinary \(dX\) with at most a square-root power, and the finite volume cutoff gives each specified weight a power of \(N\).

Now neutralize its true physical target charge \(\ell_Y(g_N^{(0)})\) by one remote geometry component at \(M=\lceil N^3\rceil>N\):
\[
 \widehat g_N=g_N^{(0)}
       -e_M\,\ell_Y(g_N^{(0)})/d_M .
\]
The charge has norm (in scalar \(L^2(dX/X)\)) at most \(C N^{4/3}\log(1+N)\|g_N^{(0)}\|\), by the actual \(\ell^2\) size of the \(d_n\)'s on \(n\le N\). The new coefficient is divided by \(d_M\asymp M^{5/6}\log M\), so this changes the physical target by \(O(N^{-7/6})\) in norm, uniformly in the input. The target is now genuine finite and threshold neutral at each scalar value, and remains compact smooth. All fixed weighted/Sobolev norms of this new target are polynomially bounded in \(N\), including the remote site, since \(M\) itself is polynomial. Consequently
\[
 \|\widehat g_N-g\|_{L^2(dX/X)}
       \le C N^{-1/12}\|f\|_{\mathscr Y}.
\]
This exact neutrality is essential for the next true inverse; it is not a replacement of the original spin-network Laplacian.

## 3. A polynomial approximate auxiliary forcing for that target, with finite neutral physical preimage

Use the exact original inverse threshold Green theorem. Since \(Y\widehat g_N\) is finite and has zero true threshold charge,
\[
 w_N=Y Q^{-1}Y\widehat g_N
\]
is an actual finite geometry profile, and \(K K^* w_N=\widehat g_N\). In particular \(u_N=K^*w_N=T_1\widehat g_N\) is an auxiliary profile of the exact desired target, not an assumed spectral cutoff of the mass. Its finite weighted/Sobolev norms (of \(w_N\)) are polynomial in \(N\): the finite inverse Green entries on \(n,m\le M\) have the explicit actual bound \(2h_{\min(n,m)}^{(0)}/(c\sqrt{nm})\); the two factors \(Y\) and a fixed finite matrix dimension \(M=N^3\) have only polynomial costs. Neutrality makes the inverse output identically zero beyond this finite set, not merely small there. The scalar derivatives commute with these true fixed geometry factors.

The desired compact auxiliary forcing to realize this target is \(r_N=Q_d \partial_X u_N-G(X)u_N\). It is not required itself to lie in the actual \(K^*\) range. The exact identity \(u_N=K^*w_N\) and the geometry factors yield the following decomposition:
\[
 r_N=J z_N+K^*\eta_N,\quad
 z_N=i\mathcal R K^*\partial_X w_N,\quad
 \eta_N=-\alpha (KK^*)\partial_X w_N-c_4 w_N
                    +V^{1/3}D_X V^{1/3}(KK^*)w_N.
\]
Here the first term is the real odd factor \(\mathcal B=J\mathcal R\). The even preimage follows exactly from \(G=c_4I-JD_XJ^*\), \(J=K^*V^{1/3}\), \(J^*K^*w_N=V^{1/3}(KK^*)w_N\). These latter physical geometry rows are finite shifts with polynomial (indeed for the last combined row uniformly bounded) coefficients. Thus \(\eta_N\) remains finite geometry, with all the required fixed weighted scalar norms polynomially bounded. \(z_N\) has the true \(Q^{1/2}\)-graph norm with fixed scalar derivatives polynomially bounded: \(\mathcal R\) maps ordinary Hilbert vectors into \(D(Q^{1/2})\) with a bounded graph map by the genuine central \(Q^{1/2} S L_2=R L_2\) identity. All profiles in this decomposition retain the finite original scalar support of the chosen target. No assertion about the mass \(a^2\) domain is used here.

For a smooth geometry taper \(\chi_L\) from \(L\) to \(2L\),
\[
 \|J(1-\chi_L)z\|\le C L^{-1}\|z\|_{D(Q^{1/2})}.
\]
Indeed \(J=Q^{1/2}Z^{-1}\), and the exact edge identity applied to \(Z^{-1}(1-\chi_L)z\) has first gradient factor \(O(L^{-1})\); the derivative factor \(O(n^{-2})\) after reduction is bounded in norm by \(C/L\) times the ordinary physical norm (use \(n|\Delta z_\mathrm{mult}|^2|\chi_n|^2\lesssim n^{-2}|\chi_n|^2/n\) on the tail). The smooth transition has the same derivative bound. This is a genuine graph estimate, extended by the finite energy core; no commutator with a spectral projection of \(Q\). Consequently approximate \(r_N\) by the genuine physical auxiliary source
\[
 K^* \gamma_N,\qquad
 \gamma_N=V^{1/3}\chi_L z_N+\eta_N .
\]
Take \(L=\lceil N^b\rceil\) with \(b\) sufficiently large fixed. Since the \(H^k(dX;D(Q^{1/2}))\) norms of \(z_N\) are already bounded by a fixed polynomial in \(N\), the difference \(\|r_N-K^*\gamma_N\|_{H^k(dX)}\) can be made \(O(N^{-B})\|f\|_{\mathscr Y}\) for any fixed prescribed \(B,k\) by choosing \(b\) large enough. The actual finite physical source \(\gamma_N\) has \(\mathscr Y\) norm at most a polynomial of \(N\): its finite volume support is \(\lesssim\max(2L,M+O(1))\), the \(V^{1/3}\) factor costs a power of \(L\), all scalar derivatives and the scalar support \(X\lesssim N\) are controlled polynomially. This is the role of smooth cutoff and finite scalar mollification; no rate of arbitrary dense inverse-approximation is presumed.

Finally neutralize the external physical charge \(\ell_Y(\gamma_N)\) as in §1, at another site \(P_*=\lceil N^{b'}\rceil\) larger than its support for a suitably large fixed \(b'\). Since the charge's fixed-order Sobolev norms grow only polynomially in \(N\), its auxiliary correction norm is bounded by that polynomial times \(P_*^{-7/6}/\log(1+P_*)\): \(\|K^* e_{P_*}\|=O(P_*^{-1/3})\) from the exact source diagonal \(Q_{nn}\), and \(d_{P_*}\asymp P_*^{5/6}\log P_*\). Choose \(b'\) large enough to preserve the desired \(O(N^{-B})\) auxiliary error in \(H^k\). The correction's physical \(\mathscr Y\) norm may grow as a positive power, since its one weighted geometry site is \(P_*\), but remains polynomial in \(N\). Call the new genuine compact neutral external physical forcing \(\widetilde g_N\). We have achieved
\[
 \|K^*\widetilde g_N-r_N\|_{H^3(dX)}\le C N^{-B}\|f\|_{\mathscr Y},
 \qquad
 \|\widetilde g_N\|_{\mathscr Y,\rm control}\le C N^c\|f\|_{\mathscr Y},
\]
with support \(X\lesssim N\). Every step, including the two charge corrections, is linear in the original input and uses fixed exponents and selected lattice sites independent of the input (for fixed \(N\) and control family).

## 4. True damped approximation and polynomial maps

Solve the actual damped equation with external forcing \(\widetilde g_N\) and zero left data, and transport its physical result back by the same fixed scalar translation; define this resulting genuine joint-domain vector to be \(B_Nf\). It belongs to the same control family because the new forcing is finite geometry, compact smooth and neutral. Its \(\mathscr Y\) norm is the external control norm just bounded. The auxiliary discrepancy from the compact desired \(u_N=K^*w_N\) obeys the same damped equation with zero left data and forcing \(K^*\widetilde g_N-r_N\) of compact support \(X\lesssim N\). This forcing is small in the genuine auxiliary norm, irrespective of its possibly large physical preimage.

For explicit uniformity of its physical norm estimate, the basic modified \(u,v\) energy estimates on \([x_0,CN]\) give a polynomial-in-\(N\) bound by its \(H^3\) forcing norm (indeed the \(G'\) Gronwall factor is uniformly bounded, and one can use Cauchy--Schwarz to bound the finite source interval). On the homogeneous future the same \(p=2\) decay argument starting at \(CN\) gives energy bounded by a polynomial in \(N\) times \((1+X-CN)^{-2}\) times the squared forcing norm, with uniform coefficient integrals. Integrating in \(dX/X\) proves
\[
 \|K(u_{\rm rec}-u_N)\|_{L^2(dX/X)}
     \le C N^{b_0}\|K^*\widetilde g_N-r_N\|_{H^3}
\]
for some fixed \(b_0\) independent of the input. This is just the actual infinite-geometry damped solution stability (the original finite spectral proof projections satisfy the same estimates). Choose \(B>b_0+1\) in the preceding cutoffs. After the fixed inverse translation the physical measure comparison is bounded, and the genuine output of \(u_N\) is precisely the approximate physical target \(\widehat g_N\). Combining with §2 gives the claimed polynomial maps, for example \(d=1/12\):
\[
 \boxed{\quad
 \|B_N f-a f\|\le C N^{-1/12}\|f\|_{\mathscr Y},
 \qquad \|B_N f\|_{\mathscr Y}\le C N^c\|f\|_{\mathscr Y}.
 \quad}
\]
They extend by continuity to the control completion because its inclusion into the physical mass and homogeneous graphs is continuous.

Finally this estimate implies a precise positive **fractional mass regularity**, useful for controlling ultraviolet energy forms of a recursive dressing. For the chosen mass selfadjoint extension \(A\), \(A f=af\) on the control domain and \(\|A B_N f\|\le C N^c\|f\|_{\mathscr Y}\). Thus the genuine spectral tail of \(Af\) above \(|A|=\Lambda\) has norm at most \(C(N^{-d}+\Lambda^{-1}N^c)\|f\|_{\mathscr Y}\); choose \(N\) of order \(\Lambda^{1/(c+d)}\). By dyadic summation \(f\in D(|A|^{1+\sigma})\) for any \(0<\sigma<d/(c+d)\) with the corresponding homogeneous graph bound. This is not \(D(A^2)\), and the exponent is not claimed optimal. No spectral smoothness of the homogeneous graph under the exact controlled squeeze is inferred. The result deliberately supplies the quantitative actual common-domain approximants required for the recursive ultraviolet *form* construction, rather than assuming that a dense common Hilbert domain alone could yield those bounds.
