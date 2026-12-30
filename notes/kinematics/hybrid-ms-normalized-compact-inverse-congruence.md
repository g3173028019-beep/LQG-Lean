[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual normalized massive MS inverse-congruence: compact inverse geometry, bounded mass coefficients, and true auxiliary ESA

This is an exact structural reduction of the original combined normalized weak background coefficient of arXiv:1503.03907v2, not an independent bounded-background model. The prior genuine one-matrix UV dressing theorem needs a selfadjoint realization of \(a=(4d_e)^{-1}V^{-1/3}J_{\rm src}V^{-1/3}\) on the physical background. We show that its full nonlocal even inverse is an inverse of a concrete compact injective geometry map, that every normalized weak coefficient becomes bounded under this *one* actual change of unknown (the odd coefficient is compact and injective), and that the resulting auxiliary first-order generator is essentially selfadjoint on its natural unweighted Hilbert space. The original Hilbert norm is different, with exact compact weight \(K^*K\): the auxiliary ESA is **not** ESA or extension existence of \(a\). We also prove a genuine constraint on possible physical-background eigenvectors which lie in the earlier normalized positive comparison graph: they vanish identically for sufficiently large absolute scalar field on each half-line.

## 1. Exact compact inverse of the actual homogeneous inverse form factor

On the original positive \(\varepsilon=4\) lattice use \(Q=cJ_0\), \(V_n=V_*n\), \(p=bV^{-1/3}\) as in the original normalized weak mass coefficient. Set \(Y=V^2p>0\), so \(Y_n\asymp V_n^{4/3}\) by the exact published inverse-volume asymptotic. Denote \(T_1=\overline{Q^{-1/2}Y}\) from finite geometry. Its initial finite-input domain uses the true inverse-half threshold theorem. The genuine energy identity is
\[
 \|Q^{1/2}h\|^2=c\sum_{n\ge0}(n+\tfrac12)
                 |\chi_{n+1}-\chi_n|^2,\qquad
 \chi_n=\sqrt n h_n,\quad\chi_0=0.
\]
It gives \(Q\le C V^2\) in form on finite vectors (bound the squared difference by twice the endpoint squares); hence also \(D(V)\subset D(Q^{1/2})\) by the genuine closed form-core approximation.

The adjoint-defined map
\[
 K=(Q^{1/2}Y^{-1})^*,\qquad K^*=Q^{1/2}Y^{-1},
\]
is bounded and compact: \(Y^{-1}\) maps all vectors into \(D(V)\), and the tail bound
\[
 \|Q^{1/2}Y^{-1}(1-P_N)\|
 \le C\sup_{n>N}(V_n/Y_n)=O(N^{-1/3})
\]
gives actual finite-rank approximations, where \(P_N\) is the finite volume projector. \(K^*\) is injective by injectivity of \(Q\) and \(Y^{-1}\); its range includes all \(Q^{1/2}h\) with finite \(h\) (take input \(Yh\)). These are dense by the genuine \(Q\) form core and injectivity. Consequently both \(K,K^*\) are injective and dense-range. On the genuine finite inverse-source \(u=Q^{-1/2}Yf\), one has \(u\in D(Q^{1/2})\), and \(K u=Y^{-1}Q^{1/2}u=f\), by the Hilbert adjoint definition of \(K\). The range of \(Q^{-1/2}Y\) on finite \(f\) is dense: again it contains all \(Q^{1/2}h\) for finite \(h\), by taking \(f=Y^{-1}Qh\), which is finite since the true \(Q\) row is finite-range. Thus the closure of the graph on finite inputs is precisely the closed inverse of the bounded injective map \(K\): approximate arbitrary \(u\) by this true finite-input range, and use boundedness of \(K\). This proves
\[
 \boxed{T_1=K^{-1},\qquad D(T_1)=\operatorname{Ran}K.}
\]
None of \(Q^{-1},Q^{-1/2}\) has been bounded or spectrally cut.

## 2. Every transformed weak coefficient is bounded; odd is compact and injective

Take the new unknown \(u=T_1 f\) and recover physical geometry \(f=Ku\). The three true local form factors then descend to bounded maps
\[
 \begin{split}
 L_0&=Q^{1/2}pK=Q^{1/2}V^{-2}Q^{1/2},\\
 L_1&=VpK=V^{-1}Q^{1/2},\\
 L_2&=V^{1/3}K
     =(V^{4/3}Y^{-1})(V^{-1}Q^{1/2}).
 \end{split}
\]
Here every displayed right factor with unbounded \(Q^{1/2}\) is its actual bounded extension: \(Q^{1/2}V^{-1}\) and its adjoint are bounded by the preceding form inequality. The equalities hold first on the dense genuine finite-input \(T_1\) range (where \(K u=f\) finite and \(Y^{-1}Q^{1/2}u=f\)). Extend by closedness of the original left form maps and boundedness of the right factors. No separate \(Q\) product domain is presumed.

The crucial true odd factor is
\[
 C'K=\overline{Q^{-1/2}V^{1/3}}K
    =(Q^{1/2} d Q^{-1/2})^*,
 \qquad d_n=V_n^{1/3}/Y_n\asymp n^{-1}.
\]
It is bounded **compact**, not a replacement for the singular inverse. To prove this use the original homogeneous edge-energy norm. The exact published \(b_n\) expression gives \(|d_n|\le C/n\), \(|d_{n+1}-d_n|\le C/n^2\). For a finite \(h\) the true endpoint yields
\[
 |\chi_n|^2\le C(1+\log n)\|Q^{1/2}h\|^2
\]
by weighted Cauchy--Schwarz of its finite telescoping gradients, since the partial harmonic resistance is \(O(1+\log n)\). In the exact product difference
\[
 \Delta(d\chi)_n=d_{n+1}\Delta\chi_n +(d_{n+1}-d_n)\chi_n,
\]
the first term is uniformly form bounded and the second costs at most \(C\sum_n(n+1)^{-3}(1+\log(n+1))\|Q^{1/2}h\|^2\), finite. Thus \(d\) is bounded in the pure \(Q^{1/2}\)-energy norm; no ordinary \(L^2\) term or spectral gap is required. The same bound for \(d(1-P_N)\) tends to zero in energy operator norm: the smooth tail estimates give vanishing sums and \(O(N^{-1})\) first-factor supremum, while the single jump contributes \(O((1+\log N)/N)\) to the squared bound by the same telescoping estimate. Consequently \(Q^{1/2}dQ^{-1/2}\), initially defined on dense \(Q^{1/2}h\) of finite \(h\) by \(Q^{1/2}dh\), has a compact bounded extension, since each finite \(dP_N\) gives finite range and the tail bounds are in that true norm. Testing its adjoint against this dense set on \(u=T_1 f\) finite-input range gives exactly \(Q^{-1/2}V^{1/3}f\) by the spectral inverse-half identity. Closure proves the claimed left-factor identity on all \(K u\).

With the true bounded \(R=\overline{\Lambda_0Q^{-1/2}}\), define
\[
 \mathcal B=\frac{d_o}{4d_e}(R L_2)^*(C'K).
\]
This is compact and symmetric, hence bounded selfadjoint, because on the true finite-input graph its matrix elements are exactly the original odd symmetric weak form \((d_o/(4d_e))\,V^{1/3}S V^{1/3}\) after congruence by \(K\), with \(S=R^*Q^{-1/2}\). Symmetry extends by density and boundedness. In fact \(\mathcal B\) is injective. For \(w=V^{1/3}K u=L_2u\), the preceding closed inverse-half factor gives \(Q^{-1/2}w=C'K u\) as a genuine spectral value: test against \(Q^{1/2}h\) finite and extend on its graph core to identify \(Q^{1/2}(C'K u)=w\). If \(\mathcal B u=0\), pairing with every finite original geometry \(g=K(T_1 g)\) forces \(\langle V^{1/3}g,S w\rangle=0\), so \(S w=0\). The dense range of \(R\) follows directly since it contains \(\Lambda_0 h\) for every finite \(h\) (input \(Q^{1/2}h\)), and the true adjoint zero recurrence of \(\Lambda_0\) has no Hilbert vector: \(\chi_{n+1}=\chi_{n-1}\), \(\chi_0=0\), leaves only the non-Hilbert odd constant reduced column. Thus \(R^*\) is injective, as are \(Q^{-1/2}\), \(V^{1/3}\) and \(K\), yielding \(u=0\). The genuine geometric complex conjugation makes \(K\) real and sends \(\Lambda_0\) and \(S\) to their negatives, so \(\overline{\mathcal B}=-\mathcal B\) under this conjugation. Its nonzero compact eigenvalues are therefore paired \(\pm b_j\), accumulating at zero, with no kernel. In particular there is no bounded inverse of this actual odd matrix on the infinite geometry Hilbert space.

## 3. Exact scalar differential expression after the inverse congruence, and its ESA in the auxiliary Hilbert space

On either nonzero scalar half-line use the genuine unitary half-density coordinate \(t=\log|\phi|\), so \(D_\phi=i\partial_t\). In new unknown \(u=T_1 f\), the original even inverse expands exactly by the previously checked cross identity. The resulting weak row in the auxiliary Lebesgue \(dt\) Hilbert pairing is
\[
 \boxed{\quad L=\mathcal B\,i\partial_t+
      \mathcal C_0+e^{2t}\mathcal C_2-c_4 e^{4t}I,\quad
      c_4=\frac{d_2\mu^2}{4d_e}>0,\quad}
\]
where the bounded selfadjoint actual geometry coefficients are
\[
 \begin{split}
 \mathcal C_0&=\frac{(d_1\kappa-d_2\kappa^2)L_0^*L_0+
                             d_3 L_2^*L_2}{4d_e},\\
 \mathcal C_2&=\frac{(2d_2\kappa-d_1)\mu L_1^*L_1-
                             d_3d_4 L_2^*L_2}{4d_e}.
 \end{split}
\]
Write \(\mathcal C(t)=\mathcal C_0+e^{2t}\mathcal C_2-c_4e^{4t}I\). This identity holds on all compact smooth \(u(t)\) in the auxiliary Hilbert norm with one scalar derivative, by density of the true finite-input \(T_1\) range and its bounded geometry factors. The actual \(f=K u\) realizes the weak \(a\)-only form factors: \(T'\) becomes \(\kappa L_0u-\mu e^{2t}u\), the local factors above, and the odd factors compact/bounded, with compact scalar support controlling the conversion to \(\partial_\phi\). This is the normalized mass coefficient's own weak graph, **not** a proof that the other homogeneous constraint factors (e.g. \(\sqrt Q V^{-1/3}K u\)) are all controlled.

The auxiliary symmetric \(L\) on \(C_c^\infty(\mathbb R; \mathscr H_{\rm grav})\) is essentially selfadjoint in unweighted \(L^2(dt;\mathscr H_{\rm grav})\). Here is the complete deficiency proof, allowing \(\mathcal B\) compact and noninvertible as a bounded inverse. A deficiency vector \(u\in L^2\) must satisfy \(i\mathcal B u'+\mathcal C(t)u=z u\), \(\Im z\ne0\), in distributions by testing the true dense core. Locally mollify \(u\) in \(t\), writing \(u_\epsilon\). Since \(\mathcal B\) is constant bounded, the differentiated term commutes with mollification, while the locally operator-norm Lipschitz \(\mathcal C(t)\) contributes an error \(r_\epsilon=\mathcal C(t)u_\epsilon-(\mathcal C u)_\epsilon\) tending to zero in local \(L^2\) (indeed \(O(\epsilon)\) on each fixed compact interval). For any smooth real compact cutoff \(\chi\), take the imaginary part of the mollified equation paired against \(\chi^2u_\epsilon\). The potential is selfadjoint at each \(t\); ordinary integration of \(i\mathcal B\partial_t\) gives the exact term \(-\int \chi\chi'\langle u_\epsilon,\mathcal B u_\epsilon\rangle dt\). Pass \(\epsilon\downarrow0\) by the local \(L^2\) convergence to obtain
\[
 |\Im z|\int\chi^2\|u\|^2 dt
 \le \|\mathcal B\|\int|\chi\chi'|\|u\|^2dt.
\]
Now take \(\chi(t)=\chi_0(t/R)\) equal to one on \([-R,R]\), uniformly bounded by one, with derivative bounded by \(C/R\). The right side tends to zero; the left tends to the full squared norm. Both deficiencies vanish. This is ESA of the *actual transformed differential expression* in the auxiliary unweighted Hilbert pairing; no finite geometry truncation is used.

The original physical normalized mass form lives instead on the original geometry \(f=Ku\); its squared norm is
\[
 \|f\|^2=\int\langle u,Wu\rangle\,dt,\quad W=K^*K
\]
with \(W\) positive compact injective, not boundedly invertible. In these variables a physical Hilbert output \(g\) requires \(Lu=K^*g\) as distributions. On the auxiliary \(L^2\) domain one would need \(Lu\in\operatorname{Ran}K^*\) and the actual physical action is \(af=K^{-*} L K^{-1}f\) when defined on a physical input \(f\). A bounded inverse congruence theorem is unavailable here; neither density of this physical graph domain nor its selfadjointness follows merely from the proved auxiliary ESA. This identifies the precise remaining physical domain question.

## 4. Actual eigenvectors within the normalized comparison graph have zero scalar-field tail

This result does concern the original physical weak equation, not just the auxiliary spectrum. Suppose \(f\) is an actual scalar--geometry Hilbert vector in the earlier normalized comparison graph and its joint weak \(a\)-output is \(\lambda f\), with \(\lambda\in\mathbb R\). On every compact scalar \(t\) interval, the genuine comparison norms of \(T_0 f,T'f\) define
\[
 u(t)=\mu^{-1}e^{-2t}[\kappa T_0f(t)-T'f(t)] .
\]
The original closure identity for \(T'\) against finite geometry \(Q^{1/2}h\) and scalar compact tests implies \(f(t)=K u(t)\) a.e.: choose \(h=Y^{-1}g\) finite for each finite geometry \(g\), so the pairing gives \(\langle K^*g,u(t)\rangle=\langle g,f(t)\rangle\). This identifies the Hilbert vectors, not just a formal inverse. Moreover \(e^{2t}u(t)\) is globally square-integrable on the half-line in these log coordinates by the same normalized comparison graph factors. Thus \(u\) is locally \(L^2\) and square-integrable for sufficiently large \(t\), even if near \(t\to-\infty\) its unweighted norm is not controlled. Testing the true weak eigenrow against original finite geometry \(K v\) and compact scalar profiles gives
\[
 i\mathcal B u'+[\mathcal C(t)-\lambda W]u=0
\]
as distributions on the full log half-line coordinate. Extend from \(v\) in the dense finite-input \(T_1\) range to arbitrary compact smooth auxiliary profiles by finite-rank projection onto growing subspaces of this range and local boundedness of the coefficients. This uses precisely the true original weak equation as tested on its admissible finite tests.

For sufficiently large \(T\), the bounded operator
\[
 G(t)=-e^{-4t}[\mathcal C(t)-\lambda W]
 =c_4 I-e^{-2t}\mathcal C_2-e^{-4t}(\mathcal C_0-\lambda W)
\]
has \(c_4 I/2\le G(t)\le C I\) on \(t>T\), and \(\int_T^\infty\|G'(t)\|dt<\infty\). The actual weak first-order equation is \(i\mathcal B u'=e^{4t}G(t)u\). Its energy \(E(t)=\langle u(t),G(t)u(t)\rangle\) satisfies
\[
 E'(t)=\langle u(t),G'(t)u(t)\rangle
\]
in distributions. The derivative claim does not require \(\mathcal B^{-1}\) or an \(L^2\) scalar derivative of \(u\). Indeed mollify locally as above to get \(i\mathcal B u_\epsilon'=e^{4t}G u_\epsilon+r_\epsilon\), with \(\|r_\epsilon\|_{L^2(K)}=O_K(\epsilon)\) on each compact interval \(K\Subset(T,\infty)\). The ordinary derivative norm is \(\|u_\epsilon'\|_{L^2(K)}=o_K(1/\epsilon)\) by translation continuity of \(L^2\) and the zero integral of the derivative mollifier. In the differentiated smooth energy, the real part of \(\langle u_\epsilon',i\mathcal B u_\epsilon'\rangle\) vanishes exactly by bounded selfadjointness of \(\mathcal B\). The cross error therefore tends to zero in \(L^1(K)\) by the preceding two bounds, and the quadratic energy and remaining derivative term converge locally in \(L^1\). This proves the displayed distributional identity and the locally absolutely continuous representative of \(E\).

Consequently \(|E'|\le(2/c_4)\|G'\|E\) a.e. If \(E(t_0)>0\) at any \(t_0>T\), the elementary lower Gronwall estimate gives strictly positive uniform lower bound for \(E(t)\) for all \(t\ge t_0\), because \(\|G'\|\) is integrable. This contradicts \(u\in L^2((T,\infty); \mathscr H_{\rm grav})\). Hence \(E=0\) there and \(u=f=0\) a.e. for sufficiently large \(t\). In the original coordinate this means the supposed comparison-graph eigenvector vanishes for \(|\phi|> e^T\) on either scalar half-line.

Backward uniqueness across the indefinite \(G(t)\) regions has not been proved: the actual \(\mathcal B\) is compact with no bounded inverse. Thus this zero-tail conclusion is not absence of all physical eigenvectors, and does not exclude a genuinely enlarged indefinite physical domain beyond the earlier comparison graph. It is a genuine necessary constraint on original weak eigenstates in that graph. The open full selfadjoint \(a\)-realization and the subsequent joint unbounded homogeneous/perturbation operator remain distinct.


## 5. Physical (not auxiliary) separate even operator on large scalar values: exact local inverse and stronger volume smoothing

There is a further useful consequence on the original physical Hilbert space for the **even part alone**, without discarding any of its genuine inverse or local coefficients. Define
\[
 Z=YV^{-1/3}\asymp V,\qquad
 J=L_2^*=Q^{1/2}Z^{-1},\qquad
 P=J^*J=Z^{-1}QZ^{-1}.
\]
Here \(J\) is bounded injective with dense range (the same finite-source and injectivity argument as above), and \(P\) is the exact bounded finite-range row, with uniformly bounded coefficients since the true \(Q\) row grows as \(n^2\) while \(Z\asymp n\). The notation \(J\) here denotes this transformed bounded map, not the original \(J_0\). Further \(L_0=(Q^{1/2}V^{-2}Z)L_2\) and \(L_1=(V^{-1}Z)L_2\), with their left coefficients bounded. Thus
\[
 \mathcal C(t)=-q I+J D(t)J^*,\quad q=c_4 e^{4t}=c_4|\phi|^4,\qquad
 D(t)=D_0+e^{2t}D_2,
\]
where the exact genuine bounded geometry rows on \(u\)-space are
\[
 D_0=\frac{(d_1\kappa-d_2\kappa^2)ZV^{-2}QV^{-2}Z+d_3 I}{4d_e},
 \qquad
 D_2=\frac{(2d_2\kappa-d_1)\mu(V^{-1}Z)^2-d_3d_4I}{4d_e}.
\]
\(D_0\) is a bounded finite-range real symmetric row and \(D_2\) a bounded real diagonal row. Together with \(P\), they preserve every fixed real polynomial volume-weight graph with uniform bounds depending on the exponent: each coefficient is bounded, each shift is finite, and \((V_{n+1}/V_n)^p\) is bounded on the true positive lattice for fixed \(p\). This improves the merely auxiliary bounded coefficient description by identifying its exact local structure.

For sufficiently large \(|\phi|\) the genuine \(\mathcal C(t)\) is bounded negative definite with a bounded inverse. Therefore the actual separate physical even coefficient at this scalar value admits a selfadjoint operator with inverse
\[
 R_{\rm even}(t)=K\mathcal C(t)^{-1}K^* .
\]
Indeed this is bounded compact selfadjoint, injective and dense-range since \(K,K^*\) are injective/dense and \(\mathcal C(t)\) boundedly invertible. Its unbounded inverse is selfadjoint on its actual range. It has exactly the separate weak even action on that graph: if physical \(f=Ku\), a Hilbert output \(g\) of this even weak row requires \(\mathcal C(t)u=K^*g\), by testing the dense true finite-input \(T_1\) range. This forces \(f=R_{\rm even}(t)g\). Conversely this expression has \(u=\mathcal C(t)^{-1}K^*g\) and its actual geometric weak factors have precisely that joint form value. No bounded inverse is assumed for the original physical geometry \(K\).

In fact \(R_{\rm even}\) has **strong volume smoothing** not assumed in the comparison graph. Define the true local map \(H=KJ\). On finite inputs the original finite-range row gives
\[
 H=Y^{-1}Q Z^{-1},\qquad KK^*=Y^{-1}Q Y^{-1}.
\]
The identities extend as bounded operators (the products on the shown finite core have uniformly bounded row coefficients). The rows of \(H,H^*\) have coefficients \(O(V^{-1/3})\), since \(Y\asymp V^{4/3}\), \(Z\asymp V\), \(Q\) has row coefficients \(O(V^2)\), and neighboring volume ratios are bounded. Similarly \(KK^*\) has row coefficients \(O(V^{-2/3})\). Consequently \(H,H^*:D(V^s)\to D(V^{s+1/3})\) are bounded for every fixed \(s\ge0\), and \(KK^*:\mathscr H_{\rm grav}\to D(V^{2/3})\) is bounded, directly by their finite shifts and weights.

Use the exact bounded Woodbury identity in the *actual* even inverse:
\[
 R_{\rm even}(t)
 =-q^{-1}KK^*
  -q^{-2}H(I-q^{-1}D(t)P)^{-1}D(t)H^* .
\]
Its finite-volume origin is not assumed; it is the ordinary operator identity for the true bounded factors. The inner Neumann inverse exists not only in the original \(u\)-Hilbert norm but in the \(V^{1/3}\) graph for sufficiently large \(|\phi|\): on that graph \(q^{-1}\|D(t)P\|\le C(1+|\phi|^2)/|\phi|^4\to0\), by the actual finite-range coefficient bounds. The two inverses agree by uniqueness on their common dense graph space. The actual \(H^*\) first adds \(1/3\) moment, the inverse and \(D(t)\) preserve it, and \(H\) adds a further \(1/3\). Hence
\[
 \boxed{\quad
 \|V^{2/3}R_{\rm even}(t)\|\le C|\phi|^{-4},
 \qquad |\phi|\ge \Phi_0 .
 \quad}
\]
This is a true new physical norm estimate. In particular, on the large scalar region any original normalized comparison-graph vector with a *separate even Hilbert weak output* automatically has the stronger \(V^{2/3}\) moment there, by the actual inverse just proved. These separate even operators also define a measurable selfadjoint direct integral over that original scalar region: their bounded inverses are norm-continuous in the scalar and uniformly bounded there, so spectral resolvents are measurable, and the ordinary direct-integral operator is well-defined. It is not a frozen scalar approximation of a coefficient with derivative; the even coefficient has no scalar derivative to begin with.

This strong even smoothing makes the previously established genuine odd adjoint-domain obstruction relevant without arbitrary extra moment assumptions whenever the even row is separately Hilbert on this region. It still does not show the even row is separately Hilbert whenever the full combined even+odd row is Hilbert. The latter may require genuine singular cancellations, and precisely this remains to be shown in the physical weighted graph. The local \(P,D_0,D_2,H\) identities above give additional exact tools for tackling it.
