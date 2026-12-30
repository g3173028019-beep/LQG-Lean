[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full-scalar normalized massive MS mass coefficient: actual joint dense symmetric domain by scalar-coordinate transport

For the original normalized gauge-invariant MS weak mass coefficient of arXiv:1503.03907v2, no nonzero ordinary compact-scalar separated tensor is a Hilbert output probe, even for nonfinite geometry. We now construct an **actual dense symmetric operator domain for this mass coefficient on the entire original scalar--geometry Hilbert space**, with the genuine nonlocal inverse and derivative coefficients combined before taking their Hilbert outputs. This uses the companion positive damped continuation on the large-scalar half-line and a new exact scalar-coordinate transport identity, bypassing any initial-value assumption in the indefinite small-scalar region. The resulting symmetric operator is real in the original conjugation, so it has selfadjoint extensions. This is **existence of a selfadjoint extension of the actual dense normalized mass weak operator**, not essential selfadjointness, a selection of extension, or selfadjointness after adding the distinct unbounded homogeneous generator to the full perturbative constraint.

## 1. Actual joint range regularity on the large-scalar region

Use the exact compact inverse-congruence notation of the preceding result. \(f=K u\), \(W=K^*K\), \(Y=V^2p\asymp V^{4/3}\), \(Z=YV^{-1/3}\asymp V\), \(J=Q^{1/2}Z^{-1}\), \(P=J^*J=Z^{-1}QZ^{-1}\). In particular \(J=K^* V^{1/3}\) on the actual multiplication domain, with bounded extension, and \(J^*=L_2=V^{1/3}K\). \(J\) is injective and dense-range. Write \(D(t)=D_0+e^{2t}D_2\) for the exact bounded finite-range geometry rows in the previous physical even inverse calculation, so
\[
 \mathcal C_j=J D_j J^*,\quad
 \mathcal C(t)=JD(t)J^*-q(t)I,\quad q(t)=c_4e^{4t},
 \qquad \mathcal B=J\mathcal R,\quad
 \mathcal R=\frac{d_o}{4d_e}R^*(C'K)
\]
with \(R=\overline{\Lambda_0 Q^{-1/2}}\) and the true compact inverse-half factor \(C'K\). All these identities were established on the finite-input inverse graph and extended by its actual dense range, including the symmetric interpretation of \(\mathcal B\).

A key **actual weighted bound for the odd coefficient after a local geometric row** is
\[
 V P\mathcal R:\mathscr H_{\rm grav}\longrightarrow\mathscr H_{\rm grav}
 \ \text{bounded}.
\]
Indeed if \(y=L_2u=V^{1/3}Ku\), then \(C'K u=Q^{-1/2}y\) in the exact spectral inverse domain. By the genuine central sandwich theorem \(w=R^*C'K u=S y=Q^{-1/2}R y\), so \(w\in D(Q^{1/2})\), \(Q^{1/2}w=R y\). Both its actual norm and its actual half-form norm are bounded by \(C\|u\|\).

Next \(Q Z^{-1}\) maps \(D(Q^{1/2})\) to the physical geometry Hilbert space boundedly in its graph norm. Check the exact finite row in reduced coordinate \(\chi_n=\sqrt n w_n\). For \(\zeta_n=Z_n^{-1}\) one has \(n|\zeta_n|=O(1)\), \(|\zeta_{n+1}-\zeta_n|=O(n^{-2})\) from the original regularized inverse volume. The two terms in \(Q Z^{-1}w\) have reduced differences
\[
 c\sqrt n (n\pm\tfrac12)
       [\zeta_{n\pm1}(\chi_n-\chi_{n\pm1})
                   +(\zeta_n-\zeta_{n\pm1})\chi_n].
\]
The first terms cost at most the true edge-energy norm \(\|Q^{1/2}w\|\), and the second at most \(C\|w\|\), since their row factor is \(O(n^{-1/2})\chi_n=O(w_n)\). The first genuine endpoint obeys the same finite bound. Extend by actual \(Q^{1/2}\)-form-core approximation and the closed \(Q\), using boundedness of \(Z^{-1}\), to deduce \(Z^{-1}w\in D(Q)\) and the claimed estimate. Finally \(V P=VZ^{-1}QZ^{-1}\) on this domain, with \(VZ^{-1}\) bounded. This proves the actual \(V P\mathcal R\) bound, without applying a bare inverse power to a distribution.

Let \(u\in H^1_{\rm loc}(dt;\mathscr H_{\rm grav})\) have an actual physical joint weak Hilbert output \(g\) on the large-scalar interval, so the actual differential equation is
\[
 \mathcal B i u'+J D(t)J^*u-q(t)u=K^*g .
\]
Since \(K^*=J V^{-1/3}\), it gives
\[
 u=J\zeta,\qquad
 q(t)\zeta=D(t)P\zeta+\mathcal R i u'-V^{-1/3}g
\]
with the genuine local Hilbert vector \(\zeta\) defined by the first equation's right-hand side divided by \(q\), using \(J^*u=P\zeta\). Apply the bounded \(P\) and solve on \(P\zeta\):
\[
 (qI-PD(t))P\zeta=P\mathcal R i u'-P V^{-1/3}g.
\]
The last expression has a positive \(V^{1/3}\) moment, by the preceding exact odd bound and the bounded finite-shift real \(P\). The true finite-range rows \(D_j,P\) preserve the \(V^{1/3}\) graph, and \(q^{-1}\|PD(t)\|_{D(V^{1/3})}\le C e^{-2t}\to0\). At sufficiently large \(t\) the inverse by the convergent Neumann series agrees on the graph with the ordinary Hilbert inverse. Therefore
\[
 \boxed{\quad
 \|V^{2/3}f(t)\|=\|V^{1/3}L_2u(t)\|
       =\|V^{1/3}P\zeta(t)\|
 \le C e^{-4t}\big(\|u'(t)\|+\|g(t)\|\big).
 \quad}
\]
In particular this stronger volume moment is a *consequence of the genuine joint output* plus locally regular auxiliary derivative, not an assumption of separate even and odd outputs.

For \(j=0,2\), the genuine local row \(D_j\) preserves this weighted space; define the true physical Hilbert vectors
\[
 g_j(t)=V^{1/3}D_j P\zeta(t).
\]
Then \(\mathcal C_j u(t)=J D_j P\zeta(t)=K^*g_j(t)\) and
\[
 \|g_j(t)\|\le C\|V^{2/3}f(t)\|
 \le C e^{-4t}(\|u'(t)\|+\|g(t)\|).
\]
This is a genuine **range assertion about the combined-domain vectors**. It does not say \(C_0,C_2\) have independent physical Hilbert outputs for an arbitrary Hilbert auxiliary vector or that the even singular term \(qI\) does. Nor does it require a separate Hilbert-valued odd coefficient, which would contradict the original weighted odd theorem.

## 2. Actual damped global half-line inputs and homogeneous tail estimates

Use the companion positive continuation on a large log-scalar half-line. Fix \(\alpha>0\) and the genuine bounded dissipative \(Q_d=i\mathcal B-\alpha W\). The actual forced equation
\[
 Q_d u'=H(t)u+K^*g_{\rm ext},\qquad H(t)=-\mathcal C(t)>cI
\]
gives the original joint weak Hilbert output \(g=g_{\rm ext}+\alpha K u'\). For smooth compact external physical sources starting after the left endpoint with zero initial value, the actual continuation proof constructs \(u\in H^1_{\rm loc}\) (indeed sufficiently high local derivative graph), \(f=Ku\), with the full normalized mass comparison factors square integrable. A sufficient regularity is an external \(H^4\) control. On the future tail \(g_{\rm ext}=0\), the true scalar coordinate \(X=e^{4t}/4\) gives
\[
 u_X=v,\qquad
 Q_d v=G(X)u,\quad
 G(X)=c_4I-(4X)^{-1/2}\mathcal C_2-(4X)^{-1}\mathcal C_0>cI.
\]
The proved actual smooth-volume interpolation of the odd operator with \(K\) has exponent \(2/3\); the repeated positive modified-energy estimates give \(\|u\|^2,\|v\|^2=O(X^{-2})\), the weighted physical-source estimate \(\int X\|K v\|^2dX<\infty\), and the actual global comparison derivative factor bound \(\int X^{1/2}\|L_2v\|^2dX<\infty\). All these estimates are homogeneous in the initial/forcing norms; in particular, if the auxiliary compact smooth trajectory \(u_0\) is prescribed on a bounded interval, approximate its true damped forcing \(Q_d u_0'-H u_0\) in \(H^4\) by original sources \(K^*g_{\rm ext,j}\) with finite scalar-geometry tensors (dense range of \(K^*\)), and start zero to the left. The difference to \(u_0\), continued by zero outside its compact support, obeys the same damped equation with \(H^4\)-small forcing and zero left data. Its local and full future physical/comparison norm errors therefore tend to zero, not just terminal trace errors in the auxiliary space. This is precisely the positive half-line damped construction, with its actual finite-projection proof and physical energy estimates; no approximation of the geometry in our final weak outputs.

The extra range estimate of §1 applies throughout such a large-scalar solution. On its future tail \(u'=4Xv\) and \(g=\alpha K u'\), hence \(\|g_0(t)\|+\|g_2(t)\|\le C(\|v\|+\|Kv\|)=O(X^{-1})\). Thus each \(g_j\in L^2(dt)\) globally on this half-line, including its finite local support region. This stronger weighted-domain conclusion follows from the actual coupled equation; the comparison-graph norm alone would not have supplied it.

## 3. Exact scalar transport bypasses the indefinite small-field region

Work on one of the two genuine scalar half-lines (positive or negative). Write \(x=|\phi|^4/4=e^{4t}/4>0\), with \(dt=dx/(4x)\); retain the actual log scalar half-density convention. Dividing the true weak equation by \(4x\) gives the exact expression
\[
 i\mathcal B u_x+
 \left((4x)^{-1}\mathcal C_0+(4x)^{-1/2}\mathcal C_2-c_4 I\right)u
       =(4x)^{-1}K^*g .
\]
The differential coefficient and the scalar identity part are now **constant in this particular coordinate**; the remaining geometry coefficients are the real ones whose actual range property has just been proved. This is an identity of the original coefficient, not a modification of the mass or a frozen scalar.

Choose any original compact scalar interval with \(x\ge\delta>0\). Take a fixed positive translation \(c\) sufficiently large that its translated interval \(X=x+c\) lies entirely in the positive-damping region of §2. Use an old genuine damped solution \(u_{\rm old}(X)\) vanishing for \(X<c+\delta\), with all its actual physical range properties. Extend it by zero for such smaller \(X\), as it already has zero left data and indeed vanishes on a neighborhood before the forcing. On the original \(x>0\), set
\[
 u_{\rm new}(x)=u_{\rm old}(x+c),\qquad f_{\rm new}=K u_{\rm new}.
\]
These vanish for \(x<\delta\), and have no interface delta because the old extension was genuinely homogeneous zero at that endpoint. Multiply the translated divided equation by \(4x\) and return to the original \(t\) coordinate. The scalar \(-c_4 I\) term and the derivative term translate exactly, while the remaining two coefficient differences are true Hilbert outputs by \(\mathcal C_j u_{\rm old}=K^* g_j\) from §1. Explicitly the genuine original weak output of the transported vector is
\[
 \boxed{\quad
 g_{\rm new}(x)=\frac{x}{x+c}\,g_{\rm old}(x+c)
 +(1-\frac{x}{x+c})g_0(x+c)
 +\sqrt{4x}\Big(1-\sqrt{\frac{x}{x+c}}\Big)g_2(x+c).
 \quad}
\]
The coefficients are bounded on \(x>0\) for fixed \(c\), including the last coefficient (it tends to zero at infinity and is continuous and zero at the origin). On the support \(x\ge\delta\), \(dx/(4x)\le(1+c/\delta)dX/(4X)\), so each actual physical Hilbert source term remains square integrable. The same measure comparison proves the transported physical norm is finite.

All normalized **mass** comparison factors remain integrable, not just the weak output on compact tests. Indeed \(\partial_t u_{\rm new}=(x/(x+c))\,\partial_{t_X}u_{\rm old}\); on the support the time coordinate powers satisfy \(e^{jt}\le e^{jt_X}\) for \(j\ge0\), whereas \(e^{-t}/e^{-t_X}=((x+c)/x)^{1/4}\) is bounded. Thus the true \(T_0f,T'f=\kappa L_0u-\mu e^{2t}u\), \(L_1u,L_2u,e^tL_1u,e^tL_2u,e^tC'Ku\), and the normalized scalar derivative \(e^{-t}iL_2(u'-u/2)\) are transported with bounded norm multipliers (the derivative factor additionally gets \(x/(x+c)\le1\)). These are precisely the required a-only weak factor graphs; no claim is made that the separate original homogeneous constraint's stronger graphs are preserved. In particular the transported vector lies in the genuine comparison domain and has the full joint normalized \(a\)-weak output, not separately defined singular rows. Its auxiliary \(u\) is locally \(H^1\) and actually decays at infinity, with the same \(x^{-2}\) squared-norm bound up to constants.

## 4. Dense global physical domain, symmetry, and selfadjoint extensions

Compact smooth auxiliary profiles away from the scalar endpoints on each half-line, mapped by \(K\), give a dense physical Hilbert class because \(K\) has dense range. For any such target \(K u_0\) choose its support \(x\ge\delta>0\), translate its compact auxiliary profile up into the old large-scalar region, and use the positive damped control approximation of §2. The physical and full normalized mass comparison norms of the old approximation errors tend to zero by the homogeneous future estimates as well as the local ones. Translating back by the preceding exact identity and the bounded norm comparison gives a sequence of actual global physical joint-output vectors converging to \(K u_0\) in the physical norm and its normalized mass comparison norm. The transported physical outputs are Hilbert for each member, but are not asserted bounded along such an approximation. This proves **dense physical norm domain** for the normalized combined weak coefficient on the entire original scalar space, including compact targets in the small-\(|\phi|\) region. It also proves comparison-norm approximability of every original finite-geometry compact scalar test, since for those its genuine \(u_0=T_1 f_0\) is a smooth compact Hilbert-valued auxiliary profile. Both scalar half-lines are included and the singleton \(\phi=0\) is null in the original Hilbert space.

Define a physical operator \(A_{\rm joint}\) on the linear span of these actual transported joint-output vectors on both scalar half-lines, together with their ordinary complex conjugates, with the just proved full joint weak Hilbert output. This output is unique because the actual finite geometry compact scalar tests are Hilbert-dense; hence the graph defines a linear operator. Conjugating preserves the actual graph and row: \(K,\mathcal C_0,\mathcal C_2\) are real, the geometric conjugation sends \(\mathcal B\) to \(-\mathcal B\), while ordinary conjugation sends \(i\) to \(-i\); hence the full original first-order scalar differential term \(i\mathcal B\partial_t\) is real. The domain span is dense and is invariant under this conjugation by construction.

For any pair of domain vectors integrate their actual auxiliary equations \(L u_f=K^*A_{\rm joint} f\) and \(L u_\ell=K^* A_{\rm joint}\ell\) on a finite log-scalar interval. Local \(H^1\) regularity, bounded selfadjoint \(\mathcal B,\mathcal C(t)\), and the physical \(f=Ku_f,\ell=Ku_\ell\) yield by ordinary integration by parts exactly
\[
 \langle f,A_{\rm joint}\ell\rangle_{[a,b]}
 -\langle A_{\rm joint} f,\ell\rangle_{[a,b]}
    = i\,[\langle u_f,\mathcal B u_\ell\rangle]_{a}^{b}.
\]
Every member of the finite linear span has identically zero sufficiently far to the negative end of each log half-line and auxiliary norm tending to zero at the positive end by the global damped tail estimates, also after finite scalar translations. Therefore the right side tends to zero. The two original physical Hilbert output pairings on the left converge absolutely by Hilbert Cauchy--Schwarz. Summing the independently supported half-lines gives the exact global vanishing boundary form and hence symmetry of \(A_{\rm joint}\). No ordinary auxiliary unweighted resolvent or degenerate-weight Fredholm inverse was assumed.

A densely defined symmetric operator is closable. Its closure here commutes with the ordinary antiunitary real conjugation, by graph closure of the established symmetry. This antiunitary maps the positive/negative deficiency spaces onto one another, so they have equal dimensions. The ordinary von Neumann extension theorem therefore proves
\[
 \boxed{\quad \text{The original normalized combined massive MS mass coefficient
 has a densely defined genuine joint weak symmetric realization and admits
 real selfadjoint extensions of this realization.}\quad}
\]
One may choose conjugation-compatible deficiency-space bases and identify them to retain the real symmetry of an extension. This does not assert that the deficiency spaces are nonzero, and does not assert uniqueness or essential selfadjointness.

For precision about extension fidelity, use the closure of the finite original compact scalar tests in the complete a-only comparison graph. Every constructed domain vector belongs to this closure: multiply by compact scalar smooth cutoffs; the normalized factors are globally integrable and the derivative product term tends to zero by the same actual weighted graph bound (each vector vanishes sufficiently far at the negative end), so these cuts converge in the comparison norm. On a compact scalar interval its actual \(H^1\) auxiliary profile can be approximated in \(H^1\) by finite-input \(T_1\)-range valued smooth profiles, whose physical \(K\) images are true finite geometry scalar tests. Bounded transformed factor identities ensure convergence in every normalized mass comparison factor there. Hence the joint form equality initially on finite tests extends by continuity to their comparison closure for the constructed \(A_{\rm joint}\) vectors. The preceding dense-control transport argument also approximates every such finite original scalar test by \(A_{\rm joint}\) domain vectors in this comparison norm. Thus for any selfadjoint extension \(A_{\rm ext}\) and any member \(f\) of its domain which also belongs to that comparison closure, test \(\langle A_{\rm joint}\xi_k,f\rangle=\langle\xi_k,A_{\rm ext}f\rangle\) with the domain approximants to a finite test, using the continuous true symmetric mass form, and pass to the limit. Its extension action on that intersection is exactly the actual joint weak mass row. Outside the comparison closure the original weak form need not be defined, so no stronger assertion about that extra extension domain is made. This is extension existence of an explicitly dense operator made from the actual weak rows, rather than a choice of arbitrary unrelated selfadjoint background matrix.

The unbounded-background normalized perturbation-only spectral direct integral from the earlier one-matrix dressing theorem can now in principle use a chosen such selfadjoint mass realization. However the resulting physical selection of extension, the addition of the distinct unbounded homogeneous generator \(G\), compatibility with its domain, and undoing the unbounded free-coefficient physical congruence still require separate proofs. None of those are inferred from this joint normalized mass extension existence. This also does not supply a zero physical spectral density or prove any published effective perturbation approximation inadequate.
