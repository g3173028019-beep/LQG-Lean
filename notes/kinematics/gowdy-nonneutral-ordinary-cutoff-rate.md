[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-A Gowdy: quantitative simultaneous unweighted threshold/UV removal at a nonneutral zero eigenparameter

The true full original \(K_s=sT+H_A+s^2D_0\) and its interaction-tail-only UV cutoff \(K_{s,M}\) act on the identical original all-mode balanced Fock space; all free spectators are kept. Let \(s_0>0\) be a possible true zero-eigenparameter, \(P=E_{K_{s_0}}(\{0\})\), and assume its actual finite matrix \(A_0=P(T+2s_0D_0)P\) on \(P\mathscr H\) is invertible. Its sign may be either definite orientation or mixed. Then for ordinary smooth compact transverse/clock profiles crossing \(s_0,D=0\), with finite tensor values \(f\in D(\mathcal A_*)\) (in particular true finite-volume/finite-occupation tests), the uncut ordinary Abel and sharp-window zero group averages converge to the same finite genuine coarea readout. Moreover the original cutoff and windows can be removed simultaneously subject to
\[
 M\eta_M\longrightarrow\infty,qquad M\to\infty,quad\eta_M\downarrow0.
\]
No flux factor is inserted. This quantitative path result uses the real full resolvent and is not a proof for arbitrary relative UV/window rates at exceptional positive or mixed slope. The previous positive-Q theorem separately treats arbitrary relative rates under its stronger same-sign hypothesis.

## 1. Actual UV tail on the true finite eigenkernel

Write \(H_{i,M}\) for the original Hint retaining modes \(m\le M\) (the free Hamiltonian \(H_0=\sum mN_m\) is never cut). On its actual separated domain
\[
 \|(H_i-H_{i,M})v\|\le C M^{-1/2}\|(H_0+1)v\|.
\]
Indeed the diagonal tail is at most \(M^{-2} H_0\). For finite portions of the pair-annihilation tail \(B=\sum_{m>M}m^{-1}a_ma_{-m}\), Cauchy--Schwarz gives
\[
 \|Bv\|^2\le \Big(\sum_{m>M}m^{-2}\Big)
      \sum_{m>M}\|a_ma_{-m}v\|^2
 \le C M^{-1}\|H_0v\|^2,
\]
since the commuting actual number operators obey \(N_m^+N_m^-\le N_m^2/4\). For its creation adjoint, the exact finite-sum commutator is
\([B,B^*]=\sum_{m>M}m^{-2}(N_m+1)\); thus
\(\|B^*v\|^2=\|Bv\|^2+\langle v,[B,B^*]v\rangle\le C M^{-1}\|(H_0+1)v\|^2\).
Uniform Cauchy tail bounds allow passage from finite sums to the actual full graph tail. These estimates are on the genuinely conserved balanced Fock space.

The known true eigenstate volume-moment theorem gives every vector in \(P\mathscr H\) all polynomial volume moments with weighted \(H_0,H_i\) graph norms. The adaptive conjugate \(\mathcal A_*\) has only nearest-volume shifts with coefficients bounded in every Fock direction by \(C(1+\log(n+1))\). The source difference is exactly \(s^2\operatorname{diag} B_{0,n}(H_{i,M}-H_i)\), where the actual \(B_{0,n}=O((n+1)^{-2/3})\). Applying the preceding tail estimate with the corresponding volume weight, then the longitudinal shift bound for \(\mathcal A_*\), gives
\[
 e_M:=\sup_{s\in J}\|(K_{s,M}-K_s)P\|_{\mathscr H\to D(\mathcal A_*)}
       \le C_J M^{-1/2}.
\]
Here (J) is a fixed small compact interval about \(s_0\); \(D(\mathcal A_*)\) has its Hilbert graph norm. The true coefficient decay and eigenstate weighted graph result suffice; no \(H_0H_i\) product is applied. Include \(M=\infty,e_\infty=0\).

## 2. Uniform actual shifted-kernel resolvent and true spectral-window mass

The previous neutral-threshold analysis removed precisely the original actual zero eigenspace by \(K_s^\#=K_s+\Lambda P\), \(\Lambda\in\mathbb R\setminus\{0\}\), proving uniform adaptive LAP near \(s_0,z=0\), for its true full weighted resolvent. The identical proof applies jointly to \(K_{s,M}^\#=K_{s,M}+\Lambda P\) for all sufficiently large (M): the uniform compact-remainder Mourre theorem and its norm continuity were already proved for the original all-spectator cutoffs, and the fixed finite-rank bounded (P) has the real weighted moment and commutator domains used in that shifted-kernel argument. The cutoff perturbation converges on the original core; the fixed added finite rank row and commutators remain compact and norm-continuous after the actual common smooth energy filters. Hence after shrinking (J) and a fixed energy neighborhood,
\[
 \|W R^\#_{s,M}(z) W\|\le C,qquad
 R^\#_{s,M}(z)=(K_{s,M}^\#-z)^{-1},\quad
 W=\langle\mathcal A_*\rangle^{-1}.
\]
This is uniform for \(s\in J\), \(M\) sufficiently large (or infinite), and small \(z\) in the upper half-plane.

Set \(d=s-s_0\) and \(U=(K_{s,M}-K_{s_0})P\), so
\[
 U=d L_1+d^2L_2+E_{s,M},\qquad
 L_1=(T+2s_0D_0)P,\quad L_2=D_0P,\quad
 \|E_{s,M}\|_{\mathscr H\to D(\mathcal A_*)}\le e_M .
\]
The true earlier eigenstate separated weighted graph moments give \(L_1,L_2\) the same graph codomain. Thus \(\|U\|_{\to D(\mathcal A_*)}\le C(|d|+e_M)\). On \(P\mathscr H\), \(F=P R^\# P\) has the exact original finite-source identities
\[
 R^\# P=\frac{P-R^\# U}{\Lambda-z},\qquad
 F=\frac{I}{\Lambda-z}-
    \frac{P U-U^*R^\# U}{(\Lambda-z)^2}.
\]
They require only the actual single Hamiltonian action on these common-domain vectors. The uniform real-parameter weighted LAP bounds \(U^*R^\# U\) in norm by \(C(|d|+e_M)^2\). With \(F\to\Lambda^{-1}I\) at the reference point, its finite inverse therefore satisfies
\[
 \|F^{-1}-\Lambda I-d A_0\|\le C(|z|+e_M+d^2).
\]
This estimate uses no parameter derivative of the complementary boundary resolvent. Because \(A_0\) is a genuine invertible finite Hermitian matrix, for \(z=ih\), \(0<h<h_0\), and \(C_0(h+e_M)\le |d|\le d_0\), with \(C_0\) large and \(d_0\) small fixed, the inverse of \(F^{-1}-\Lambda I\), as well as \((I-\Lambda F)^{-1}\), has norm at most \(C/|d|\). The constants are independent of the original cutoff.

For a fixed \(f\in D(\mathcal A_*)\), the actual weighted LAP also bounds \(P R^\# f\) and \(\langle f,\Im R^\# f\rangle\) uniformly by its graph norm and squared norm, respectively. Furthermore the first exact identity above gives
\[
 \Im F=h(R^\# P)^*R^\# P
         \le C \big(h+(|d|+e_M)^2\big)I.
\]
Here \(h\|R^\# Uv\|^2=\langle Uv,\Im R^\# Uv\rangle\) and the same weighted LAP is used. The true original unmodified resolvent \(R=(K_{s,M}-ih)^{-1}\) obeys \(R=R^\#(I+\Lambda P R)\) and
\[
 \Lambda P R f=\Lambda(I-\Lambda F)^{-1}P R^\# f.
\]
It follows from the ordinary positive resolvent identity \(\Im R=hR^*R\), and the preceding bounds applied to \(f+\Lambda PR f\), that on the stated exterior region
\[
 \langle f,\Im Rf\rangle
    \le C_f\left(1+\frac{h+(|d|+e_M)^2}{d^2}\right)
    \le C'_f(1+h/d^2).
\]
On the remaining region \(|d|<C_0(h+e_M)\) just use the total actual spectral mass of (f). Since the sharp projection of \(K_{s,M}\) on ([-h,h]) is bounded by \(2h\Im R\), integrate in (s). The exterior integral of the \(h^2/d^2\) contribution is \(O(h^2/(h+e_M))=O(h)\); the central region costs \(O(h+e_M)\). The resulting true finite averaged spectral measure is
\[
 \boxed{\quad \nu_{M,f}([-h,h]):=\int_J
       \langle f,E_{K_{s,M}}([-h,h])f\rangle\,ds
       \le C_f(h+e_M).\quad}                                  \tag{1}
\]
This also holds uncut with \(e_M=0\). No assertion of a bounded pointwise parameter spectral density, analytic embedded eigenbranch, or arbitrary small-window uniform bound independent of \(e_M\) is needed. For a finite tensor sum of fixed such (f)'s with bounded scalar profiles one applies this positive bound termwise by Cauchy--Schwarz.

## 3. Genuine ordinary clock threshold bound and simultaneous limits

Use the actual unweighted clock variable (D), with \(q=1/(2\gamma^2)>0\) and Lebesgue measure \(dS\,dD/2\). Let \(r_\eta(t)=\eta/[\pi(t^2+\eta^2)]\). A one-variable scaling gives
\[
 \int_{\mathbb R}r_\eta(\lambda+qD^2)dD
       \le C_q\big(\max\{|\lambda|,\eta\}\big)^{-1/2}.
\]
For \(|\lambda|\le\eta\) scale \(D=\sqrt{\eta/q}\,u\), and bound the resulting integral uniformly for \(\lambda/\eta\in[-1,1]\) by compact-domain boundedness and the quartic tail. Otherwise scale by \(\sqrt{|\lambda|/q}\): the remaining Poisson integral of \(\pm1+u^2\) is uniformly bounded at widths \(0<\eta/|\lambda|\le1\), since the only roots, when present, are the two simple roots \(u=\pm1\); substitution on small root neighborhoods and a direct quartic-tail bound suffice. For \(|D|\le b\), \(|\lambda|>2qb^2\), the simpler estimate is \(C\eta b/\lambda^2\).

Apply these bounds to (1), integrating first the actual spectral measure and (D). Take (b) fixed small and \(\eta\le qb^2\). Inside \(|\lambda|\le2qb^2\), the innermost \(|\lambda|\le\eta\) contribution is \(O(\sqrt\eta+e_M/\sqrt\eta)\). The dyadic shells from \(\eta\) through \(b^2\) sum to \(O(b+e_M/\sqrt\eta)\). On exterior shells from \(2qb^2\) to the fixed \(h_0\), the alternate bound gives \(O(\eta/b+\eta e_M/b^3)\); the remaining distant spectrum has uniformly finite mass and costs \(O(\eta b)\). Since \(\eta\le qb^2\), these are bounded by the same \(O(b+e_M/\sqrt\eta)\). Thus for the actual smooth finite tensor tests \(F(S,D)=\sum_i g_i(S,D)f_i\), with support in either branch of (J) and compact in (D),
\[
 \boxed{\quad
 \langle 1_{|D|\le b}F,r_\eta(C_M)
                   1_{|D|\le b}F\rangle
  \le C_F(b+e_M/\sqrt\eta),\qquad C_M=K_{|S|,M}+qD^2 .
 \quad}                                                     \tag{2}
\]
The constant includes the source measure normalization. The genuine normalized symmetric sharp-window filter \(1_{[-\eta,\eta]}/(2\eta)\) is at most \(\pi r_\eta\), so (2) applies to it too. Cross pairings follow by positivity.

At fixed \(b>0\), insert a smooth scalar clock cutoff zero on \(|D|\le b\) and one on \(|D|\ge2b\). The ordinary coarea calculation of the earlier good-parameter analysis works there irrespective of exceptional (s): the compact-support spectral multipliers evaluated at \(D=\pm\sqrt{(E-\lambda)/q}\) now have a common bounded continuous modulus in (E) by the honest Jacobian and cutoff from zero, and true common-core strong resolvent convergence applies to each \(K_{s,M}\). Hence the away-threshold density has locally uniform convergence near zero when \(M\to\infty\), including along either narrowing Abel or sharp energy windows. Now (2) with \(e_M/\sqrt\eta\le C/\sqrt{M\eta}\to0\) makes the removed small-clock contribution arbitrarily small by taking \(b\downarrow0\). The same uncut proof has \(e_M=0\). The limiting genuine positive coarea value is finite: (1) with \(e_M=0\) itself yields an integrable \(|\lambda|^{-1/2}\) ordinary threshold tail by dyadic summation. The original overall group-average factor \(2\pi\) is unchanged.

This proves the stated path-controlled true physical pairing for every invertible \(A_0\), including the orientation not covered by the harmonic positive-slope argument. It does not prove ordinary convergence for arbitrary simultaneous \(M,\eta\) near these exceptional parameters; the precise unresolved estimate is (1) with better dependence below \(h\sim e_M\), or a direct replacement of the \(e_M/\sqrt\eta\) term in (2). A genuinely neutral \(A_0\) remains subject to its actual second-order Schur threshold analysis. All estimates here are analytic on the original source, with no new Lean arithmetic filler.
