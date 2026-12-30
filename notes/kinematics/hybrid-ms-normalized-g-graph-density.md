[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual common normalized MS mass / homogeneous operator domain: approximation in the homogeneous graph on the punctured finite-test core

The previous result proves a dense real common Hilbert weak-output domain of the original normalized combined MS mass \(a\) and normalized homogeneous \(G_{\rm norm}\), and selfadjoint-extension existence at every finite interaction cutoff. Its density was in the physical Hilbert norm, not the homogeneous operator graph, because finite-geometry physical preimages of auxiliary forcings could have growing weighted norms. We now show that the same damped construction approximates every original **finite-geometry smooth compact scalar test supported away from \(\phi=0\)** in the actual \(G_{\rm norm}\) Hilbert graph as well. This is a useful strengthening for studying the homogeneous coupling to \(a\)-dependent Fock dressing. It does not establish a graph-core property for an arbitrary homogeneous selfadjoint extension (particularly its scalar boundary at zero), nor invariance of that graph under functions of a chosen mass extension.

## 1. A genuine auxiliary half-form graph core

Use the original normalized compact notation \(K=(Q^{1/2}Y^{-1})^*\), \(Y=V^2p\asymp V^{4/3}\), \(J=Q^{1/2}Z^{-1}\), \(Z=YV^{-1/3}\), \(H=KJ=Y^{-1}QZ^{-1}\). The exact inverse geometry gives
\[
 D(V^{4/3}K)=D(Q^{1/2}),\qquad
 YK u=Q^{1/2}u
\]
on that domain. The forward implication for \(u\in D(Q^{1/2})\) is the defining adjoint identity of \(K\). Conversely if \(YK u\) is Hilbert, pair against finite \(h\):
\[
 \langle Q^{1/2}h,u\rangle=\langle K^*Yh,u\rangle
                       =\langle h,YK u\rangle .
\]
The finite geometry \(h\)'s are the genuine \(Q^{1/2}\) graph core, so selfadjointness of \(Q^{1/2}\) proves the reverse inclusion and the identity. \(V^{4/3}Y^{-1}\) is boundedly invertible by the actual regularized inverse-volume coefficient. Hence the two graph norms are equivalent.

The actual finite input image \(K^*c_{00}=Q^{1/2}c_{00}\) is a graph core for \(Q^{1/2}\), not merely Hilbert-dense. Indeed use the genuine dual Hahn exact spectral representation of \(Q=cJ_0\), \(d\mu(\nu)=8\nu^3/\sinh(\pi\nu)d\nu\). The graph measure of \(Q^{1/2}\) is \((1+c\nu^2)d\mu\), and the finite input image consists of \(\sqrt c\,\nu\) times the finite polynomials in \(\nu^2\). Multiplication by \(\nu\) identifies density there with density of those even polynomials in \(\nu^2(1+c\nu^2)d\mu\). This latter measure has finite exponential moments below \(\pi\); orthogonality to all even powers gives, by Cauchy--Schwarz, an even finite complex measure with a nonzero exponential moment, hence analytic Fourier transform on a connected strip. All its moments vanish (odd by parity), so its Fourier transform and itself vanish. This proves the genuine graph core. In particular compact smooth forcings in \(D(Q^{1/2})\) and its Sobolev-in-scalar graph can be approximated in that graph by finite \(K^*\) image forcings, using growing graph-orthogonal finite-dimensional projections with basis in this range. Every such approximation has a fixed finite physical geometry preimage in \(K^*\). Its physical preimage norm need not stay bounded, which we avoid using below.

## 2. Direct physical weighted estimate for any auxiliary forcing in this graph

On the sufficiently large scalar interval, write \(x=e^{4t}/4\), \(f=Ku\) and the actual damped auxiliary initial-value equation
\[
 (i\mathcal B-\alpha W)u_x=G(x)u+h(x),\qquad
 G(x)=c_4I-JD_xJ^*,\quad
 D_x=(4x)^{-1}D_0+(4x)^{-1/2}D_2 .
\]
Here \(D_j\) are the exact bounded local finite-shift rows identified in the earlier compact inverse proof, \(H=KJ\) is the actual local bounded row of order \(V^{-1/3}\), and \(W=K^*K\). These estimates allow general genuine auxiliary \(h\in H^k(dx;D(Q^{1/2}))\) compact with zero before its support, not necessarily in the range of \(K^*\). They will be used for a *difference* of forcings; individual actual mass-domain inputs still use \(h=K^*\widetilde g\).

Applying \(K\) to this actual ordinary auxiliary equation gives the following direct physical identity, with no inverse of \(K^*\):
\[
 (c_4 I-\mathcal A_x) f
    =iK\mathcal B u_x-\alpha KK^* f_x-K h,\qquad
 \mathcal A_x=H D_x V^{1/3}.
\]
Indeed \(J^*u=V^{1/3} f\) and \(K W u_x=KK^* f_x\). \(\mathcal A_x\) is a real finite-shift row preserving each fixed \(D(V^s)\) graph with norm \(O_s(x^{-1/2})\): the order \(V^{-1/3}\) of \(H\) cancels the final \(V^{1/3}\) factor and the actual \(D_x\) uses fixed shifts with bounded neighboring volume ratios. Thus \(c_4 I-\mathcal A_x\) is invertible with a common bound on all the finitely many needed graphs, for sufficiently large left endpoint; its graph inverse agrees with the ordinary Hilbert inverse by uniqueness. Moreover \(KK^*=Y^{-1}QY^{-1}\) is the actual local row gaining \(2/3\) volume weight. The crucial stronger map is
\[
 V^{4/3}K\mathcal B:\mathscr H_{\rm grav}\to\mathscr H_{\rm grav}
 \quad\hbox{bounded}.
\]
In fact \(K\mathcal B=H\mathcal R=Y^{-1}QZ^{-1}\mathcal R\), where \(Q^{1/2}\mathcal R\) and \(\mathcal R\) are bounded by the actual central \(S\) spectral identity. The original reduced-edge \(QZ^{-1}\) form-graph bound in the global scalar-transport proof applies, and \(V^{4/3} Y^{-1}\) is bounded. This is a different gain from falsely assuming the odd row itself maps arbitrary positive-volume-moment vectors to physical Hilbert vectors.

Write \(v=u_x,w=u_{xx}\). First invert the direct physical identity in \(D(V^{2/3})\):
\[
 \|V^{2/3}f\|\le C
    \big(\|v\|+\|f_x\|+\|V^{2/3}Kh\|\big) .
\]
This is legitimate since the last right member is ordinary Hilbert by assumption on \(h\), the second gains \(2/3\) from \(KK^*\), and the first the stronger \(4/3\) from \(K\mathcal B\). For the derivative \(f_x=K v\), use the genuine differentiated equation with auxiliary forcing \(G'u+h'\), or directly differentiate the bounded physical identity:
\[
 (c_4 I-\mathcal A_x) f_x
 =iK\mathcal B w-\alpha KK^*f_{xx}-Kh'+\mathcal A'_x f .
\]
The sign of the last term follows by differentiating the left coefficient. \(\mathcal A'_x\) preserves \(D(V^{2/3})\) with norm \(O(x^{-3/2})\). Thus
\[
 \|V^{2/3}f_x\|\le C
   \big(\|w\|+\|f_{xx}\|+\|V^{2/3}Kh'\|
                     +x^{-3/2}\|V^{2/3}f\|\big).
\]
Finally use the **same** original physical equation in the \(D(V^{4/3})\) graph:
\[
 \boxed{\quad
 \|V^{4/3}f\|
   \le C\big(\|v\|+\|V^{2/3}f_x\|+\|V^{4/3}Kh\|\big).
 \quad}
\]
Every inverse acts on a genuine weighted Hilbert right-hand side already obtained at the preceding step; there is no assumed regularity of the unknown. In particular these three estimates depend on the true auxiliary half-form forcing graph and its derivatives, not on a bound for any chosen physical preimage \(K^{-*}h\). They apply to the actual weak limits of the damped auxiliary construction because \(u,v,w\) are locally Hilbert functions, \(K\) bounded, and all these physical finite-shift identities pass in the ordinary local Hilbert norm (or as distributions with their resulting Hilbert representatives).

Take \(\theta=7/10\), \(p=7/3>2\), and the genuine stronger damped-tail derivative theorem of the common \(G+a\) proof. Its actual \(u,v,w\) pointwise decay squared \(O(x^{-p})\) and weighted \(\int x^2\|K w\|^2dx\) are homogeneous in the compact forcing \(H^4\) norm, and apply without a physical range assumption on that forcing. On the homogeneous future these three physical estimates therefore yield \(\|V^{4/3}f(x)\|^2=O(x^{-p})\) with constants homogeneous in the forcing graph norm. On the finite initial interval their square integrals are controlled by the same norm and the genuine local Sobolev estimates. Consequently the actual geometric row norms
\[
 \int\|V^{4/3}f\|^2dt+\int\|\phi^2V^{4/3}f\|^2dt
\]
are bounded by that squared auxiliary forcing graph norm; for the second, \(dt=dx/(4x)\), \(\phi^4=4x\) on the right tail, so ordinary \(\int x^{-p}dx\) suffices. The actual scalar second derivative \(\pi_\phi^2 f=-e^{-2t}(f_{tt}-2f_t+3f/4)\) has its physical squared integral bounded by the genuine \(x^2\|K w\|^2\) estimate plus the lower derivative estimates. The zero initial data and compact left vanishing give no scalar derivative delta. These are exactly sufficient for the true normalized homogeneous Hilbert row: \(V^{-2/3}\pi_\phi^2\) bounded on that scalar second derivative, normalized \(V^{-1/3} QV^{-1/3}\) finite-shift row of order \(V^{4/3}\), and \(\mu V^{4/3}\phi^2\). This proves continuity of its physical graph output from the stated auxiliary forcing graph, without assuming the forcing itself has a bounded physical preimage. All constants are for a fixed initial large scalar point, forcing support interval, and fixed actual parameters, not uncontrolled dependence along the approximation.

## 3. Approximation of finite original tests in the normalized homogeneous graph

Take an original finite-geometry compact smooth scalar target \(f_0\) with support away from zero on either half-line. Translate the positive \(x\) coordinate to a larger old interval as in the exact scalar-coordinate transport proof; its scalar derivatives and geometry vectors remain finite. On that large old interval set \(u_0=T_1 f_0\), with zero extension as a compact auxiliary profile. Its desired compact damped forcing is
\[
 h_0=(i\mathcal B-\alpha W)(u_0)_x-G(x)u_0 .
\]
This is smooth compact and in \(H^k(dx;D(Q^{1/2}))\) for every fixed finite \(k\), as can be checked **without** assuming a Hilbert output of \(a\) on the finite target. Indeed the just proved graph identity reduces the check to \(K h_0\in D(V^{4/3})\) and the same for its scalar derivatives. All terms satisfy it:
* \(K\mathcal B(u_0)_x\) by the true bounded \(V^{4/3}K\mathcal B\) map.
* \(K W(u_0)_x=KK^*(f_0)_x\), a finite geometry vector by the actual local row.
* \(K c_4 u_0=c_4 f_0\), finite.
* \(K\mathcal C_j u_0=H D_j J^*u_0=H D_j V^{1/3}f_0\), finite because the exact \(H,D_j\) are fixed finite-shift rows.

Scalar differentiation of these identities retains the same bounds and compact support. This explicitly uses the original local quadratic coefficients, rather than postulating \(a f_0\) as an operator output (it generally is not).

Approximate \(h_0\) in \(H^4(dx;D(Q^{1/2}))\) by \(h_j=K^*\widetilde g_j\) with finite actual smooth compact physical preimages, using the graph core of §1 and preserving the same compact scalar support. Each genuine damped solution \(u_j\) then gives the already constructed actual normalized mass/homogeneous common-domain vector on the large scalar half-line. Its difference to the compact auxiliary target \(u_0\) is the ordinary genuine damped initial solution with forcing \(h_j-h_0\). The preceding graph-continuity estimates apply directly to that forcing difference, although it need not have an actual uniformly bounded physical preimage. Therefore \(K u_j\to f_0\) in the **normalized homogeneous graph** \(\|f\|+\|G_{\rm norm}f\|\) on the old half-line, including the entire actual right tail. This is more than the prior norm-density result, but does not imply convergence of the \(a\) outputs.

Translate back by the actual \(x\mapsto x+c\) transport; each approximant keeps its genuine common-domain Hilbert outputs by the earlier stronger physical estimates. The weighted geometric norms and the physical scalar second derivative norms used above transport continuously under the fixed measure ratio \(X/x\le1+c/\delta\) on their common support \(x\ge\delta>0\) (the explicit scalar \(x\)-derivative weights only use \(x,X\)). The same homogeneous graph convergence therefore holds on the original target interval in the genuine physical scalar variable.

In conclusion the constructed common domain of normalized combined mass \(a\) and homogeneous \(G_{\rm norm}\) approximates every original **finite geometry, compact smooth scalar test away from \(\phi=0\)** in the true normalized homogeneous Hilbert graph. This is a graph-approximation/core statement for the closure of that punctured finite-test restriction, not a claim of density in every selfadjoint extension's graph or approximation of arbitrary nonzero scalar traces at \(\phi=0\). Each constructed input vanishes on a neighborhood of zero scalar, so it does not approximate the latter in a general \(H^2\) graph. The ultraviolet counterterm \(a^2\) and invariance of the full homogeneous graph under the infinite controlled mass squeezing remain distinct; the new graph approximation does not imply either. It nevertheless removes the previous physical-preimage-growth obstacle for this substantial genuine homogeneous core.
