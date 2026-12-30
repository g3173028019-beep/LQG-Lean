[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original normalized MS compact inverse geometry: no comparison-graph eigenvectors below a positive energy, and the auxiliary resolvent obstruction

The exact compact inverse-congruence reformulation of the original massive gauge-invariant normalized weak mass coefficient, proved in [the true compact geometry note](../kinematics/hybrid-ms-normalized-compact-inverse-congruence.md), supplies
\[
 f=K u,\quad \|f\|^2=\int\langle u,Wu\rangle dt,\quad W=K^*K,
 \qquad
 L=\mathcal B\, i\partial_t+\mathcal C_0+e^{2t}\mathcal C_2-c_4e^{4t}I .
\]
On either scalar half-line \(t=\log|\phi|\), including the actual half-density change of variables, \(K\) is the true bounded compact injective geometry inverse, \(W\) positive compact injective, \(\mathcal B\) compact bounded selfadjoint, \(c_4>0\); the auxiliary \(L\) is ESA in unweighted \(L^2(dt)\). The original physical Hilbert weak eigen-equation is \(Lu=\lambda W u\). The previous proof found vanishing scalar infinity tails for genuine eigenvectors in the comparison graph but could not propagate that zero through the indefinite regions (there is no bounded \(\mathcal B^{-1}\)). Here use two actual bounded coefficient inequalities and an energy monotonicity argument without any inverse of \(\mathcal B\). This proves **absence of all real weak eigenvectors in that comparison graph for \(\lambda<\lambda_{\rm low}\)**, where \(\lambda_{\rm low}>0\) is explicit below. It does not assert selfadjointness of the full physical \(a\) or exclude spectrum on a different enlarged domain. We also show why ordinary auxiliary Fredholm inversion of \(L-zW\) cannot resolve the physical domain question: its range is always dense and nonclosed at nonreal \(z\), with genuine escaping geometry-scalar wavepackets.

## 1. Exact bounded coefficients of the actual original normalized mass form

Use the exact operators and constants of the compact geometry derivation:
\[
\begin{split}
 \mathcal C_0&=\frac{(d_1\kappa-d_2\kappa^2)L_0^*L_0+
                              d_3 L_2^*L_2}{4d_e},\\
 \mathcal C_2&=\frac{(2d_2\kappa-d_1)\mu L_1^*L_1-
                              d_3d_4 L_2^*L_2}{4d_e},\\
 L_0&=Q^{1/2}pK,\quad L_1=VpK,\quad L_2=V^{1/3}K .
\end{split}
\]
All are the genuine bounded extensions proved there. The exact source constants satisfy \(d_1\kappa-d_2\kappa^2>0,\ d_3,d_e>0\) (the relevant integer coefficient is \(19-18=1\)). Since \(V\ge V_*\) on the original positive lattice,
\[
 \mathcal C_0\ge\lambda_{\rm low} W,\qquad
 \lambda_{\rm low}=\frac{d_3 V_*^{2/3}}{4d_e}>0 .
\]
The exact regularized inverse-volume asymptotic and absence of zero physical volume give the other needed comparison:
\(L_2=(V^{4/3}/Y)L_1\), with \(Y=V^2 p\asymp V^{4/3}\) and actual strictly positive multiplier \(V^{4/3}/Y\) bounded above and below by nonzero constants on the entire lattice. Thus \(L_1^*L_1\le C L_2^*L_2\). Consequently
\[
 -C\mathcal C_0 \le \mathcal C_2 \le C\mathcal C_0
\]
as true bounded operator form inequalities. We do not assume \(\mathcal C_2\) is positive, or that any of these matrices commute.

Take \(\lambda<\lambda_{\rm low}\). Set \(A_0=\mathcal C_0-\lambda W\), so
\[
 A_0\ge c_\lambda\mathcal C_0\ge0,\qquad
 c_\lambda=\min(1,1-\lambda/\lambda_{\rm low})>0.
\]
In particular \(\mathcal C_2\le C_\lambda A_0\) for a finite positive \(C_\lambda\). This positive bound is on the exact compact-congruence operators; it is not an assumed lower bound on the full signed physical constraint.

## 2. Genuine weak eigen-equation and integrable original energy

Let \(f\) be any genuine physical Hilbert input in the previously established normalized comparison graph, and suppose its full joint weak \(a\)-output is \(\lambda f\), for the fixed real \(\lambda\) above. As already proved by the original closed \(T'\) and \(T_0\) identities, its actual new unknown \(u(t)\) on each log scalar half-line is locally \(L^2\), \(f=Ku\), and
\[
 i\mathcal B u'+[A_0+e^{2t}\mathcal C_2-c_4e^{4t} I]u=0
\]
as distributions against the densely extended genuine finite input tests. This is the original joint weak eigen-equation, not a separated scalar assumption. Define
\[
 A(t)=A_0+e^{2t}\mathcal C_2-c_4e^{4t}I,\qquad
 G(t)=e^{-2t}A(t).
\]
The energy pairings used below are honest bounded coefficient quadratic forms on each finite scalar interval. Moreover the actual comparison graph gives the **global** integrability
\[
 \int_{\mathbb R}|\langle u(t),A(t)u(t)\rangle|\,dt<\infty .
\]
To see it, \(L_0u\) and \(L_2u\) are square integrable by the true normalized local comparison factors. Thus the \(\mathcal C_0\) expectation is integrable; \(K u=f\) is physical Hilbert, so the \(W\) expectation is integrable. The \(e^{2t}\mathcal C_2\) term is integrable because \(e^t L_1u\) and \(e^t L_2u\) are actual normalized scalar multiplication form factors \(Vp\phi f\), \(V^{1/3}\phi f\). Finally \(e^{2t}u=\mu^{-1}[\kappa T_0f-T'f]\) is square integrable by the true closed combined inverse form factor; this gives the last \(e^{4t}\|u\|^2\) contribution. In particular no unweighted global \(L^2\) norm of \(u\) near \(t=-\infty\) is demanded or presumed. All these identities are in the log coordinate with the source half-density convention.

## 3. Energy monotonicity excludes every such nonzero eigenvector

The actual weak equation reads \(i\mathcal B u'=-e^{2t}G(t)u\). Set \(E(t)=\langle u(t),G(t)u(t)\rangle\) a.e. The local distributional energy argument of the compact geometry proof applies whether or not \(G(t)\) is definite. Explicitly, mollify locally to obtain \(i\mathcal B u_\epsilon'=-e^{2t}G(t)u_\epsilon+r_\epsilon\), where on every compact scalar interval the actual locally norm-Lipschitz coefficients give \(\|r_\epsilon\|_{L^2}=O(\epsilon)\). Translation continuity and the zero integral of the derivative of the mollifier give \(\|u_\epsilon'\|_{L^2}=o(1/\epsilon)\). In the derivative of its smooth quadratic energy, the real part of the term \(\langle u_\epsilon',i\mathcal B u_\epsilon'\rangle\) vanishes by bounded selfadjointness of the actual \(\mathcal B\), while the cross error tends to zero in \(L^1\) by these two bounds. Pass locally to the true weak solution. Thus \(E\) has a locally absolutely continuous representative with
\[
 \begin{split}
 E'(t)&=\langle u,G'(t)u\rangle\\
 &=-2e^{-2t}\langle u,A_0u\rangle
       -2c_4 e^{2t}\|u\|^2\le0 .
 \end{split}
\]
This step uses no inverse of the compact operator \(\mathcal B\) and no positive-definite assumption on \(G(t)\). In particular \(E\) is real and nonincreasing.

The actual integrability of \(E_A(t)=\langle u,A(t)u\rangle=e^{2t}E(t)\) from §2 forces \(E(t)\ge0\) everywhere: a negative value at one \(t_0\) would stay at most that negative constant for all future \(t\), making \(e^{2t}|E(t)|\) nonintegrable. We need not separately assume the earlier large-positive-\(t\) vanishing result.

The exact derivative also gives
\[
 E'+2E=2\langle u,\mathcal C_2 u\rangle-4c_4 e^{2t}\|u\|^2.
\]
Since \(\mathcal C_2\le C_\lambda A_0\), substitute the defining formula for \(E\) to find
\[
 (1+C_\lambda e^{2t})\langle u,\mathcal C_2u\rangle
 \le C_\lambda e^{2t} E+C_\lambda c_4e^{4t}\|u\|^2.
\]
This rearrangement is valid also if the left expectation is negative. Insert it into the preceding derivative identity; its remaining squared-norm coefficient is nonpositive. We obtain
\[
 \boxed{\quad E'(t)\le -\frac{2}{1+C_\lambda e^{2t}}\,E(t).\quad}
\]
If \(f\ne0\) on the chosen half-line, then \(u\ne0\) on a set of positive measure by \(f=K u\). The strict negative derivative contribution \(-2c_4 e^{2t}\|u\|^2\) shows that the nonnegative monotone \(E\) must have a positive value at some earlier finite \(t_1\). In that case the backward integrated differential inequality gives, for \(t<t_1\),
\[
 E(t)\ge E(t_1)\exp\left(\int_t^{t_1}\frac{2\,dr}{1+C_\lambda e^{2r}}\right)
       \ge c\,e^{-2t}.
\]
For the second bound the difference \(2-2/(1+C_\lambda e^{2r})\) is integrable on \((-\infty,t_1]\). This implication also follows by the elementary integrating-factor inequality without dividing by \(E\). Then \(E_A(t)=e^{2t}E(t)\ge c>0\) on the entire past half-line, contradicting the established global absolute integrability. Hence \(u=f=0\).

The same argument works independently on the other scalar half-line; the point \(\phi=0\) is null for the original scalar Hilbert space. This proves
\[
 \boxed{\quad
 f\text{ in actual normalized comparison graph},\
 a f=\lambda f\text{ as the complete joint weak Hilbert row},
 \quad\lambda<\frac{d_3 V_*^{2/3}}{4d_e}
 \ \Longrightarrow\ f=0 .
 \quad}
\]
In particular there is no genuine weak comparison-graph eigenvector at the original combined normalized mass coefficient's zero or any negative real spectral value. This is a statement about joint eigenvectors even with all allowed even/odd cancellations; it does not infer a full physical-spectrum gap, as absolutely continuous spectrum need not have Hilbert eigenvectors, and a candidate selfadjoint domain can extend outside this graph. At \(\lambda\ge\lambda_{\rm low}\) the required \(A_0\) positivity is unavailable, and no absence is inferred.

## 4. The true auxiliary inverse pencil has dense nonclosed range, not a Fredholm resolvent

The original normalized physical domain question requires solving \((L-zW)u=K^*g\) with \(f=Ku\) in its actual weighted norm. Although \(L\) is SA on the auxiliary Hilbert space, the physical weight \(W\) is compact injective, not boundedly positive. The following genuine auxiliary wavepackets show that simply invoking a Fredholm inverse on the unweighted graph cannot work.

Choose normalized finite geometry \(v_N\) with smooth reduced coordinate \(\chi_n=\sqrt n(v_N)_n\) a fixed nonzero smooth function of \(n/N\) supported in \(1<n/N<2\), scaled by bounded normalization constants. Its norm is asymptotically the fixed weighted Riemann integral \(\sum|\chi_n|^2/n\), hence the normalization can be made with bounded constants. The exact \(Q\) edge energy \(\sum(n+\tfrac12)|\Delta\chi_n|^2\) is \(O(1)\) because each difference is \(O(1/N)\) and there are \(O(N)\) sites of weight \(O(N)\). Thus \(v_N\rightharpoonup0\) and \(Q^{1/2}v_N\rightharpoonup0\): test the latter first against the genuine \(D(Q^{1/2})\) dense space using selfadjointness and the former weak limit, then use its uniform norm bound. Since the true diagonal \(V^{-1}\) is compact, \(V^{-1}Q^{1/2}v_N\to0\) in norm. The exact bounded operator factorizations
\[
 L_0=(Q^{1/2}V^{-1})(V^{-1}Q^{1/2}),\qquad
 L_2=(V^{4/3}Y^{-1})(V^{-1}Q^{1/2})
\]
therefore give \(L_0v_N,L_2v_N\to0\), hence \(\mathcal C_0v_N\to0\). The genuine compact \(\mathcal B,W\) also send \(v_N\) to zero in norm.

Fix a normalized scalar smooth compact function \(\xi\) and take \(u_N(t)=\xi(t+T_N)v_N\), \(T_N\to+\infty\). These are genuine compact scalar test inputs to the auxiliary closure and normalized in its Hilbert space, weakly null. In the exact \(L-zW\) expression, the \(\mathcal B i\partial_t,\mathcal C_0,zW\) contributions tend to zero by the just proved geometry estimates; the two remaining exponential coefficients tend uniformly to zero on the escaping negative scalar support and are bounded geometry operators. Thus
\[
 \|(L-zW)u_N\|\to0
\]
for every fixed complex \(z\), using the true full auxiliary geometry and no artificial cutoff. For \(\Im z\ne0\), both \(L-zW\) and its auxiliary adjoint \(L-\overline z W\) are injective by the ordinary imaginary pairing and the actual positive injective \(W\). They are closed on the auxiliary selfadjoint \(L\) domain (bounded perturbation), so the first operator has dense range, but the above normalized approximate null sequence implies its range is not closed. It therefore has no ordinary bounded inverse on the auxiliary Hilbert space at any such \(z\).

This is not a physical no-selfadjointness result: \(K u_N\to0\) in the original weighted physical norm, so these are not normalized physical approximate eigenvectors. It proves specifically that any successful inverse-congruence construction needs range/solvability estimates on the actual \(\operatorname{Ran}K^*\) right sides and in the weighted norm, not an unweighted resolvent or Fredholm assertion. The earlier true auxiliary ESA does not on its own supply that missing estimate.
